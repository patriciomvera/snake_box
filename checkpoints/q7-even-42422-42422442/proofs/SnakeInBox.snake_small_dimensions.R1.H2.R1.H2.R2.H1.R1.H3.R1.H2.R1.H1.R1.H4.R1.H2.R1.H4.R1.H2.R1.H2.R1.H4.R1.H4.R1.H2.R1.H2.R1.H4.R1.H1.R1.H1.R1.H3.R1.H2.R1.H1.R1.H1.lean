import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 1153040265016705092) (lf 57349)) (node (lf 127005875314855) (lf 1080963977066709046) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 9371702681051725103134) (lf 13490512069) (lf 13490512069)) (node (lf 16443580645) (lf 9932333076) (lf 16443580645) (lf 16443580645))) (node (node (lf 13355901063) (lf 3457357) (lf 13355901063) (lf 13355901063)) (node (lf 95119165653132) (lf 100065222246416) (lf 95119165653132) (lf 95119165653132)) (node (lf 1974477) (lf 7822320299542938452008) (lf 1974477) (lf 1974477)) (node (lf 15772246187) (lf 1130522266879852612) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 1143993478646038544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1144009971320455214) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913395) (lf 1153040260990173192) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 17047249022) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 112162400469046) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 954873080487510088) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 1153056755543883812) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 954873085252239432) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 8264961087021922041886) (lf 15638012041) (lf 15638012041)) (node (lf 7449927751) (lf 1130522263792844822) (lf 7449927751) (lf 7449927751))) (node (node (lf 756683911430455428) (lf 3440993) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218677297294) (lf 7822131135164449013776) (lf 96218677297294) (lf 96218677297294)) (node (lf 1080987069563076752) (lf 7084360466799689891884) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507057823917) (lf 1130534362850115672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940489) (lf 107212048367632) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277846) (lf 94569274638376) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 8265060178308352278580) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 82472901722126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302673) (lf 107212987891742) (lf 1302673) (lf 1302673)) (node (lf 581699) (lf 112163608428616) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 963886876812034132) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050138345532) (lf 129754720993336) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 1080980471888609364) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285601153092) (lf 9371909846634584522782) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626571) (lf 3244397) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579237) (lf 6641611572038928285712) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 1080958476891324460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666995246) (lf 140754334695542) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1243022085866012676) (lf 12886237248) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107974313) (lf 109962706092076) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638600) (lf 8855337975369133785142) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 900827139401121836) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105569) (lf 1144037459111149664) (lf 2105569) (lf 2105569)) (node (lf 141304291786944) (lf 134153707094086) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 123158389555296) (lf 15771984011) (lf 15771984011)) (node (lf 1958091) (lf 7527055300772736909352) (lf 1958091) (lf 1958091)) (node (lf 128108608430249) (lf 16846274670) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3211639) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 864770301614358544) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 9371810776238875213870) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017710) (lf 118756383326216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 123156980039726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 9371864829330008408128) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 1153055655092715542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6641602578041397330052) (lf 107214061666350) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 139654083887216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1130537656016338952) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 17181868148) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 1153055658313941062) (lf 90119)) (node (lf 127005875298439) (lf 1144021519950659638) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012103) (lf 6715398556030482104350) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1130512368053829652) (lf 15906676933) (lf 15906676933))) (node (node (lf 22541129293831) (lf 3424597) (lf 22541129293831) (lf 22541129293831)) (node (lf 129753983254668) (lf 116557896908816) (lf 129753983254668) (lf 129753983254668)) (node (lf 1646737) (lf 900812292772921384) (lf 1646737) (lf 1646737)) (node (lf 68726792478765) (lf 1130537660042870852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 8264961099116549947444) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 90169349013516) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810573) (lf 878300893987373086) (lf 1810573) (lf 1810573)) (node (lf 8523341855) (lf 12214796342) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 9371954905720602493000) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466033208) (lf 118758396592166) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3457321) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 109964249989192) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 864777998195752990) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631238) (lf 3539297) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071952929991475342) (lf 9371657637358869921808) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 8264961094718503436332) (lf 14295916691) (lf 14295916691)) (node (lf 1080994218402152620) (lf 1130533264412213352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 105564391079976) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 8855446060660679245876) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329300533) (lf 107761669537806) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075615) (lf 878296496611885096) (lf 15101075615) (lf 15101075615)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1008922873085821012) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 108864805060676) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 116561319788628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980237) (lf 9371954882630858309662) (lf 13758980237) (lf 13758980237)) (node (lf 57731139051561) (lf 1130533259983028262) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864357) (lf 783705508053106704) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 8264952088618760306734) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194343) (lf 6124994647185017716744) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039680132456452) (lf 13423370312) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 101717040857256) (lf 123156845821996) (lf 101717040857256) (lf 101717040857256)) (node (lf 123159866671304) (lf 8855401025763917086774) (lf 123159866671304) (lf 123159866671304)) (node (lf 66528440148023) (lf 90170020102166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414894044227608610) (lf 1008900885470511148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172896167502018) (lf 139652204838996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1130484879457419272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303352131776) (lf 129756868477016) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 131954482577520) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630351) (lf 783718702192640040) (lf 1630351) (lf 1630351)) (node (lf 1080992019110461640) (lf 2097403) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 17043571204107) (lf 3342711) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098979476296319140) (lf 900799098633388048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254343) (lf 918829989817319470) (lf 65426915254343) (lf 65426915254343)) (node (lf 202317723713640) (lf 134149546344456) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 84023517546408279781031942) (lf 16107044931) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16778674346) (lf 139649654702126) (lf 16778674346) (lf 16778674346)) (node (lf 2056415) (lf 9371909865326282195008) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 107763145932836) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 6346436652957855711262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 9076770962947600744504) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 9076897081329353392216) (lf 286739)) (node (lf 8486322021408760414342) (lf 963875879145463872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 8264925058224903012382) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 1130538756333289492) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061023700435124228) (lf 3211609) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 9664659472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101173961) (lf 954855488301465640) (lf 15101173961) (lf 15101173961)) (node (lf 68727060930605) (lf 1130531063107223622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 149534722342920) (lf 3539327) (lf 149534722342920) (lf 149534722342920)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 8855301945472603127860) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056519836713138) (lf 108861046964236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 878307491057238046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 8265096220299510841420) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 9002839861568947552294) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3506477) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1008918479804039244) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 7896161313535881281566) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1130504672546062372) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 9371702673355143708688) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 8265060173910305767468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080994217999302828) (lf 140754334580840) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 123156577386536) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 98964368982068) (lf 66526426865737) (lf 66526426865737)) (node (lf 134706483601589) (lf 129751902421006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 918841537642201128) (lf 123158188507280) (lf 123158188507280)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818524) (lf 1008923972597448790) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358953183) (lf 130855037943876) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 1080981571400237142) (lf 3154485291) (lf 3154485291)) (node (lf 13758931085) (lf 6641602578033813061672) (lf 13758931085) (lf 13758931085)) (node (lf 66527500509225) (lf 140754334040102) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835723) (lf 3408241) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 7822230214356251344912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 8264961095818015064110) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194287) (lf 1153011673687425032) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 13691805772) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 139649520484396) (lf 499763) (lf 499763)) (node (lf 761883) (lf 8855446061760190873654) (lf 761883) (lf 761883)) (node (lf 69826975162423) (lf 107762206408726) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99517413531813) (lf 94568939749420) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 14362312790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 16845438984) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 17181638744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 139651063988344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040681671) (lf 7379508369780556333096) (lf 16040681671) (lf 16040681671)) (node (lf 1080992019110232232) (lf 1130522266074546232) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 918813497142902800) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 954858786836348974) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 7305793433487435923464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 983107) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 1080969472007602240) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9372058511608756486326) (lf 129753378816036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952419553314) (lf 107214464286772) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 7084306415907579953182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 9003083065844430651448) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1153056760107286632) (lf 1138821)) (node (lf 22542605918217) (lf 107215269625920) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 810734802398773278) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 16845553686) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083120300036) (lf 3440987) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 96218744414351) (lf 6420178585559972954128) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174915729) (lf 1144006672785539112) (lf 16174915729) (lf 16174915729)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956877) (lf 918841536031588368) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 131951999451166) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 7822320306140008218676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 17181016076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546511) (lf 963857187447791646) (lf 10671546511) (lf 10671546511)) (node (lf 17248559289) (lf 131954281152576) (lf 17248559289) (lf 17248559289)) (node (lf 15101321431) (lf 8855446073854818779212) (lf 15101321431) (lf 15101321431)) (node (lf 2056427) (lf 107764488110136) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 112163273277516) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 9371900839435329765406) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1130538757407031332) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 7527046280379342618640) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 8855446056262632734764) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574823) (lf 1130538762373087342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 95669054717996) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900403601495457864) (lf 8265006136212335362102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 134706416484532) (lf 91269397528596) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 417827) (lf 107213659013160) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 13691191372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 1080987064193646688) (lf 1843421) (lf 1843421)) (node (lf 1153061709118554334) (lf 118760544075846) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 9371720700947792756776) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 16846094424) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 99517816152213) (lf 819734305072136208) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718439) (lf 1153012773199069192) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087049461892) (lf 14362632278) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 778267) (lf 900825486644019264) (lf 778267) (lf 778267)) (node (lf 140204310421719) (lf 129752439291926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229469349) (lf 954870335063883822) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 15033401440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 1130522262853320712) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 92368640737296) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 9371756729744811786280) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 1008885489690476560) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1008901982096457774) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177961) (lf 7969885227341442498568) (lf 16175177961) (lf 16175177961))) (node (node (lf 819742003734659206) (lf 1015875) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 12080611380) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 8265060189303468556360) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295513) (lf 17181212708) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100617059377319) (lf 900827140072210486) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 8264898036627138740254) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1130533258372415502) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 7969885260326791331908) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 1153051260133146692) (lf 90117)) (node (lf 127004935774343) (lf 107214598504502) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 7084324430306089467934) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 16845537300) (lf 15638241477) (lf 15638241477))) (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 105562780467216) (lf 129753983303844) (lf 129753983303844)) (node (lf 1679505) (lf 7896107275837910876200) (lf 1679505) (lf 1679505)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3506557) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 92369580261406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 7084369478396991160372) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395719213236274) (lf 1153049057083326472) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 253979) (lf 878294296917508126) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 1843421) (lf 963880279473832008) (lf 1843421) (lf 1843421)) (node (lf 66528305946681) (lf 101166210285606) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 963880284506996808) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 819742001653530654) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1130531059885998102) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 3473761) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130853629149350) (lf 8855148803294062952464) (lf 130853629149350) (lf 130853629149350)) (node (lf 5839167571) (lf 8264952087519248678956) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 1130537661385048152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731940489) (lf 107212048400400) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685179542) (lf 95668786282536) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332287348821) (lf 8265096207105371308084) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306044981) (lf 90169483231246) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1581215) (lf 89620801880094) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 116561655005256) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 9371909876321398472788) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 134152767569976) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 116559172272212) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124496039062568972) (lf 8855446048566051340318) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642343) (lf 1130512369261789222) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42332338626565) (lf 3162479) (lf 42332338626565) (lf 42332338626565)) (node (lf 64325255864371) (lf 6715398548333900709904) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530437) (lf 9372026947921477763116) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503584176538450182190) (lf 76974940848136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1243039678052057092) (lf 12885450816) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288719529) (lf 112161729380396) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687700) (lf 900819989085880374) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528440377399) (lf 1153040261795479572) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1144046255204171888) (lf 843877) (lf 843877)) (node (lf 141304291655872) (lf 135253218738246) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 1144037463741677664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663119) (lf 7822203205952626606120) (lf 1663119) (lf 1663119)) (node (lf 132506789388457) (lf 16846323828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 7527172381168909221904) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 900815591039369262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 127552476479496) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 15033983072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466539) (lf 131953073193006) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 954868682172563520) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 91270471270436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113757855906) (lf 878307492533633076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 1015928) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 9003056061838852423768) (lf 155655)) (node (lf 6715398561535624495238) (lf 900827140743299136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512009) (lf 7084333437505344225310) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 1130522263658627092) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133315338247) (lf 3359063) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 117657408552976) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 9371846801737359360040) (lf 1974497) (lf 1974497)) (node (lf 68727060930661) (lf 1130538759554515012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 100066161770526) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 7379562419573154644020) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 91268860657676) (lf 16577880275) (lf 16577880275))) (node (node (lf 14765162636) (lf 819744752982736926) (lf 14765162636) (lf 14765162636)) (node (lf 1581121) (lf 12214829110) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1080973869785677896) (lf 1826911) (lf 1826911)) (node (lf 13872496543862660726840) (lf 127554489745446) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335435) (lf 3375405) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378440712) (lf 109964250021960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12175328511995280900106) (lf 9371810767442782191646) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040927463) (lf 1130538756467507222) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294115631236) (lf 3162467) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466419) (lf 6715371526736136437776) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8265006130714777223212) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 1130534363923857512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 109962437656616) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1008905280631341108) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329169461) (lf 108861181181966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581201) (lf 819747502097350696) (lf 1581201) (lf 1581201)) (node (lf 1663171) (lf 13422755912) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1080980467123880020) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 118760409858116) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 1144030866671910996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 1080950780309930014) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 1130534359494672422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3309935) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 783705508321542160) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 7084369475098456277038) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192058031) (lf 82472499068936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 13690830883) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897448) (lf 131952938975276) (lf 105565532897448) (lf 105565532897448)) (node (lf 778333) (lf 963870383869182006) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 91269531746326) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 123159664394326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 130856380121176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958111) (lf 783718702461075496) (lf 1958111) (lf 1958111)) (node (lf 1080992019110461608) (lf 1130511270958104632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 17043571204103) (lf 3408249) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098979476296319124) (lf 7822338300747308433424) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106488855) (lf 9371864819434403758126) (lf 48934106488855) (lf 48934106488855)) (node (lf 202317723697256) (lf 135249057988616) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 100615985488019) (lf 16107724912) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 8855446067257749012544) (lf 1728715) (lf 1728715)) (node (lf 1144050111280234678) (lf 108862657576996) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 963869282075697204) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6420223629252828135454) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 16845471756) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 1153040264211398712) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 1153055659521900632) (lf 548883)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 7822230222052832739358) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041038983332) (lf 140754333892628) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328842320922066958) (lf 9664692240) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16174915785) (lf 8855446054063609479208) (lf 16174915785) (lf 16174915785)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149534722326536) (lf 10939924496) (lf 149534722326536) (lf 149534722326536)) (node (lf 135802102669463) (lf 116558836432926) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 864790092555223092) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 118756651761676) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 900827138461597726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 116561118134336) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 954875279510765644) (lf 8523604055) (lf 8523604055)) (node (lf 1007731) (lf 1153022670817132582) (lf 1007731) (lf 1007731)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1080976068271767587) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 8855392005370522796062) (lf 1925323) (lf 1925323)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 6420241635954756255760) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 11275272232) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769417) (lf 7379562420672666271798) (lf 66526963769417) (lf 66526963769417)) (node (lf 134705544077493) (lf 134149948997646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 1008898686447255592) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 117661435084876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818520) (lf 1080981566635507798) (lf 193520556818520) (lf 193520556818520)) (node (lf 140204310388959) (lf 134153572876356) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 117655797940291) (lf 3020251147) (lf 3020251147)) (node (lf 15906611405) (lf 7822194198753371848744) (lf 15906611405) (lf 15906611405)) (node (lf 108807751488355205487820872) (lf 16845832248) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731940485) (lf 3457393) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 8855247882485865283600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 819750797746552878) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718443) (lf 91268592222216) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408773) (lf 14228414548) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 98967723868206) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1008906380142968886) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 108861718052886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95119098552453) (lf 107213927448620) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 139652339056726) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130504670667014152) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 135255500439656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 139648916504700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13624729743) (lf 7527082322370501181480) (lf 13624729743) (lf 13624729743)) (node (lf 1080992018976014504) (lf 1130531062167699512) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96216999387275) (lf 3539321) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772698647) (lf 8855391997673941401616) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 9371900848231422787630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194345) (lf 7969876220142187741192) (lf 16175194345) (lf 16175194345))) (node (node (lf 118208171532423) (lf 1597560) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 105561438748736) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 130852890460196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811084653856798556166) (lf 98966986260532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 7379454321087469649950) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 1130537656284774412) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 9076897063737167347768) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1144021520621748288) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 9371756724247253647390) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 1130504671606538262) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 6641539514444890226704) (lf 131403384971431) (lf 131403384971431)) (node (lf 16175079625) (lf 8264925065921484406828) (lf 16175079625) (lf 16175079625)) (node (lf 110016382146554406048989228) (lf 140754334302278) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956873) (lf 954870333050617872) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 10604183582) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 7896107282434980642868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415221) (lf 8707691942095406694412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14966579351) (lf 1008895937332641822) (lf 14966579351) (lf 14966579351)) (node (lf 17181450424) (lf 12885884992) (lf 17181450424) (lf 17181450424)) (node (lf 17114603743) (lf 1008918474770874444) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347548) (lf 108863999754296) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 1144026468625399884) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 8855401012569777553438) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 140754334023716) (lf 16577781927) (lf 16577781927))) (node (node (lf 909820592747806859) (lf 3260777) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308920467) (lf 8855211853688846254096) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 1008900882584829996) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856897071) (lf 140754334629998) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161436819) (lf 12214255651) (lf 14161436819) (lf 14161436819)) (node (lf 94300641436780481776877608) (lf 98967589650476) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 123709622509781) (lf 864791192335286326) (lf 123709622509781) (lf 123709622509781)) (node (lf 1103514964915290292) (lf 101165002326036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 1144006675268616232) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 13691224140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821465) (lf 9372026976508780085344) (lf 17248821465) (lf 17248821465)) (node (lf 1148555360443678942) (lf 127556637229126) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1080987068958376032) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 6641611585233067819048) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 16846225512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3195253) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 819734305340571664) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 8265006131814288850990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452463) (lf 101164197019656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 112161863598126) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 134150485868566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905424130181) (lf 963865983540813870) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 139653010145376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1130531058946473992) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 94567664025616) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770662473870) (lf 7379517376979811090472) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906726091) (lf 1130538758749208632) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 1080943083460100112) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 1008901982364893230) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248952557) (lf 8560181037701221892104) (lf 17248952557) (lf 17248952557))) (node (node (lf 963857191810515078) (lf 1597564) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 139650057355316) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 918844283200045128) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 1153022670682914852) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 96218610196615) (lf 918834390481076278) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 8855193846986918133790) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 1130485979774369812) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 8560181070686570725444) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 8560262136579375169606) (lf 155653)) (node (lf 100617059360903) (lf 100066497888310) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 7895981169550786134046) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1130504671472320532) (lf 15638241445) (lf 15638241445))) (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303820) (lf 109960827043856) (lf 129753983303820) (lf 129753983303820)) (node (lf 1843401) (lf 8265042157312772997160) (lf 1843401) (lf 1843401)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 94568603549726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 7379517383576880857140) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 1153055654153191432) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220749) (lf 878296495940796446) (lf 1220749) (lf 1220749)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 8855446071655795523656) (lf 14832804045) (lf 14832804045)) (node (lf 66527500640313) (lf 107763280150566) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 1080973874818842696) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 819742001921966110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 1130533258909286422) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130853629149326) (lf 711647914015047696) (lf 130853629149326) (lf 130853629149326)) (node (lf 14430150867) (lf 810742499248603180) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1130538760896692312) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187981) (lf 1144021517400522768) (lf 1187981) (lf 1187981)) (node (lf 1107986125593821334) (lf 98967321215016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 8265105214304626065460) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305913909) (lf 91268994875406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1843359) (lf 107212987924510) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 8855446078252865290324) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 135252279214136) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 116561319755860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153036) (lf 1008893186003435550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528037642341) (lf 1130522264866586662) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 3211631) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 7527055287578597376016) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 1144008871808827436) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194347) (lf 78074452492296) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243039680132456466) (lf 13087801408) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 106115288703145) (lf 116559775957036) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311374647496) (lf 9371846809433940754486) (lf 119311374647496) (lf 119311374647496)) (node (lf 69827109511255) (lf 1153051256911921172) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 954870334929666092) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 14228062292) (lf 125907571875973) (lf 125907571875973)) (node (lf 843843) (lf 1130480481410842632) (lf 843843) (lf 843843)) (node (lf 1157564758318907584) (lf 17181491270) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 131949449314371) (lf 1417261) (lf 1417261)) (node (lf 1827015) (lf 8264925063722461151272) (lf 1827015) (lf 1827015)) (node (lf 128108474212521) (lf 16846340214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 7822320286348798918672) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 8265060175009817395246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946281) (lf 129751499767816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777031044682629126) (lf 16107044899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056371) (lf 11677925422) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 954868682440998976) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 1153012775078117412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412490009117514285188) (lf 900827139937992756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036103) (lf 17046683768) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 140754333794312) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 9002902921859335503928) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 9003074076237361938520) (lf 286727)) (node (lf 8486322024707362447522) (lf 918841539252813888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133315338245) (lf 3424599) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049777679) (lf 123154966773776) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843345) (lf 918826691282436136) (lf 1843345) (lf 1843345)) (node (lf 62129722662989) (lf 140754334285892) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9346855575561) (lf 3441023) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 105563719991326) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 7527136372163099492404) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 101164465455116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 139650191573046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 109959485259848) (lf 6510338135) (lf 6510338135)) (node (lf 13872496542763149099064) (lf 134151559610406) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 1144024269602144328) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679563) (lf 900806794946347038) (lf 1679563) (lf 1679563)) (node (lf 16577798375) (lf 140754333909014) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 8264898028930557345808) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218401956012) (lf 1130537662458789992) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3422740499) (lf 11275624488) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 116559507521576) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1008905280899776564) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434676557187077582389332) (lf 118756785979406) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1843345) (lf 900812289282998307) (lf 1843345) (lf 1843345)) (node (lf 1728707) (lf 13422788680) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1144030862041382996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 127556503011396) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 1008923970718318659) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832738501) (lf 1144001175227400222) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642281) (lf 1130537658029604902) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3342703) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 9371729694952907980816) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237829) (lf 7379517380278345973806) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114734831) (lf 7305586267904576503816) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 13691543628) (lf 14295408787) (lf 14295408787)) (node (lf 105565532881064) (lf 11543707692) (lf 105565532881064) (lf 105565532881064)) (node (lf 761939) (lf 963870384137617462) (lf 761939) (lf 761939)) (node (lf 69826975260727) (lf 7305658333195195957270) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 1080971124496269356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 131955757547606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1130493675550572552) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 134154915053656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 10939760760) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1826959) (lf 9371729708147047514152) (lf 1826959) (lf 1826959)) (node (lf 8855486620552901755048) (lf 1130512370469748792) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603766799) (lf 3424633) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098977826827436180) (lf 8855355968876922372112) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254295) (lf 8265096203806836424750) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 17180983304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 983075) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1008911877969543232) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 118758262374436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724216359) (lf 963877534721294388) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 6641584558137745408030) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130504670935449612) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1153049060304551992) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1153056759033544792) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 8264952079822667284510) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3359067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594852366) (lf 139647641436176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758963857) (lf 1008898683561574440) (lf 13758963857) (lf 13758963857)) (node (lf 68726792429645) (lf 1130534361642156102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 79724190736521) (lf 878288798419763216) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 117658348077086) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 864790092823658548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306159701) (lf 129751768203276) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777399822) (lf 918841536971112478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 117660629778496) (lf 175926223028280) (lf 175926223028280)) (node (lf 6376054815) (lf 9371900864724097204300) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 1153049059096592422) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 1080976073842098252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663115) (lf 954849990474891294) (lf 1663115) (lf 1663115)) (node (lf 16040911047) (lf 1130522264732368932) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 8265105209906579554348) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574827) (lf 140754334613612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 12080021539) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 11275305000) (lf 66524816023605) (lf 66524816023605)) (node (lf 103972048137830297584173128) (lf 7527136373262611120182) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 134706416615636) (lf 135249460641806) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 319523) (lf 1008913530189774888) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 123158993305676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556802136) (lf 117656066654294) (lf 193520556802136) (lf 193520556802136)) (node (lf 1153061709118619886) (lf 135253084520516) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 117660831383638) (lf 7181033515) (lf 7181033515)) (node (lf 14832738445) (lf 8264916056523206393896) (lf 14832738445) (lf 14832738445)) (node (lf 108807751488355205487820840) (lf 16845930564) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 810727106085814288) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 9371765740242601426990) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773485231) (lf 6789149491433807593480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670933) (lf 14227767363) (lf 14295670933) (lf 14295670933)) (node (lf 499739) (lf 100067235512366) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1008906380411404342) (lf 778315) (lf 778315)) (node (lf 113039213253971786519593014) (lf 118757322850326) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125905692598437) (lf 1144021519279570988) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 131956428636256) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 17181769832) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 139651063988348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681615) (lf 8264952085320225423400) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 1130533261190987832) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508519) (lf 954842294161932304) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 963865986091106350) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248952559) (lf 8560172030501967134728) (lf 17248952559) (lf 17248952559))) (node (node (lf 118209782210711) (lf 1015843) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 131953475846196) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1144019866925072448) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393817) (lf 134151425392676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88859811120682653817520134) (lf 1144021519816441908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 7527028273677414498334) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 16845488142) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 1153055657374416952) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 918844288233209928) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143177) (lf 7379517371482252951582) (lf 15638143177) (lf 15638143177)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971407) (lf 6715326490739862650896) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101141137) (lf 783720901484331052) (lf 15101141137) (lf 15101141137)) (node (lf 132507057873069) (lf 1130531064315183192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956873) (lf 963877532305375248) (lf 9731956873) (lf 9731956873)) (node (lf 828762948696850582) (lf 10604216350) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061472918) (lf 900818889574252596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 64329148440629) (lf 81373390077966) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14966579343) (lf 1008913529518686238) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 12885917760) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1008918475039309900) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347516) (lf 118759604551736) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 963857189729648670) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 16845684774) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 774698308798349328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1008900882853265452) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 1130538762775740532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 945853788350218387) (lf 12215148598) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11511308765289750364200) (lf 100067101294636) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311441764553) (lf 9371810780636921724982) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 118757188632596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 139651667968076) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843417) (lf 123153624793184) (lf 1843417) (lf 1843417)) (node (lf 141304358904001) (lf 129755660517446) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 123158389522528) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 6715398561528040243240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205353373736) (lf 15838576667) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11610988677) (lf 3342709) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 7527136352371890192400) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 864786794020339758) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 15033172003) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007679) (lf 116559910174766) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 8265060184905422045248) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 17181098006) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 1008913530592428078) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 16107110512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 1130533257969762312) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 17181802604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679561) (lf 8264961092519480180776) (lf 1679561) (lf 1679561)) (node (lf 15906726059) (lf 140754334187576) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258007) (lf 1080943083728535568) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 9371954891426951331886) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952553) (lf 1153030365385375752) (lf 17248952553) (lf 17248952553))) (node (node (lf 963870386419851410) (lf 17046986878) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523358271) (lf 105565330604086) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 8265096218100487585864) (lf 8389369933) (lf 8389369933)) (node (lf 66528440164409) (lf 1153049058962374692) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 127005338443943) (lf 954863187500105782) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 756691606870229022) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1130493676355878932) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 1153030369411907652) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 1153040265150922822) (lf 286725)) (node (lf 127005875364007) (lf 107214598537270) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 8264916051025648255006) (lf 14564270279) (lf 14564270279)) (node (lf 16443613413) (lf 1130511268542185492) (lf 16443613413) (lf 16443613413))) (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 112159850332176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974473) (lf 900812292504485928) (lf 1974473) (lf 1974473)) (node (lf 68726792478797) (lf 1130534361507938372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745353871) (lf 3359103) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 95668115193886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 7896026217641687826484) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 8707538819708075819020) (lf 16443662547) (lf 16443662547))) (node (node (lf 1810581) (lf 810737553727979550) (lf 1810581) (lf 1810581)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 1810645) (lf 1008916275747618888) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164312) (lf 108862791794726) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 109962102505544) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7527136360068471586846) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1130534358420930582) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 3514795) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130853629116558) (lf 711647914283483152) (lf 130853629116558) (lf 130853629116558)) (node (lf 16309199059) (lf 7084369473998944649260) (lf 16309199059) (lf 16309199059)) (node (lf 1080994218402152652) (lf 140754334449752) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1187977) (lf 10940039198) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 100066832859176) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 963869284357554228) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300565) (lf 101164599672846) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12953313425) (lf 1144021518340046878) (lf 12953313425) (lf 12953313425)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 1008922872817385556) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529118) (lf 17181376568) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 116559172304980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601103884) (lf 1008893186271871006) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66527500738633) (lf 1130531060959739942) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 7084360467899201519662) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090799) (lf 81372987424776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 13423108168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565532897460) (lf 117659287601196) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 8265105215404137693238) (lf 123159866687688) (lf 123159866687688)) (node (lf 69827109511223) (lf 1153055654958497812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078338053) (lf 963864884029186092) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 14228095060) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 1130481580922486792) (lf 942147) (lf 942147)) (node (lf 1157564758318907584) (lf 127557845188696) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 131954482544752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958087) (lf 8855220874082240544808) (lf 1958087) (lf 1958087)) (node (lf 132506789159081) (lf 2097179) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 900799098364952592) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761367) (lf 918829989548884014) (lf 1761367) (lf 1761367)) (node (lf 202317723713644) (lf 130851011411976) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10256777044238822162438) (lf 16107462768) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 11677958190) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 963875881427320896) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365782) (lf 101166076067876) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 8412526037914533249156) (lf 954862087988478004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 17046683772) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 9002983986652628320312) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 1153051261475323992) (lf 548871)) (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 7895990176750040891422) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1130537656821645332) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 131951059927056) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974417) (lf 7896161319033439420456) (lf 1974417) (lf 1974417)) (node (lf 68727060930637) (lf 1130522267014070342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149534722342924) (lf 3506559) (lf 149534722342924) (lf 149534722342924)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 7822284277342989189172) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 109964048269376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 1144024264971583560) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 17181229094) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 1008918477656555596) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 918821193724297246) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 16845668388) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 7717969971) (lf 756683910288834576) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 900814491527741484) (lf 16309182611) (lf 16309182611)) (node (lf 1067481769849749676) (lf 1130538761970434152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5570224147) (lf 11544059948) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 117659019165736) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 9371954894725486215220) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434528969722038816768052) (lf 127552879132686) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843393) (lf 900827139132686376) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 8855446079352376918102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953199) (lf 129755526299716) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1080981565829988419) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 1144001175227432990) (lf 15906480325) (lf 15906480325)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758472331) (lf 3375473) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 6715425569931664982032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 7896026214343152943150) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735727) (lf 90169080578056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 13690830915) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 11543740460) (lf 516157) (lf 516157)) (node (lf 761931) (lf 9371909859828724056118) (lf 761931) (lf 761931)) (node (lf 69826975162455) (lf 101165136543766) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044026257412) (lf 107213927415852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 14362280022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1130494775062216712) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 135254426697816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 13087244408) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1958031) (lf 6715425583125804515368) (lf 1958031) (lf 1958031)) (node (lf 1049465172316979368) (lf 972878680487821339) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098979476296204436) (lf 918813496874467344) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426781003799) (lf 954858786567913518) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 1153022668803866632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145171) (lf 1335416) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 112162266251316) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1080969471739166784) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 127554355527716) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 56628540203047) (lf 98966986227764) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 6715371534432717832222) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1130522263121756172) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9003074058645175894072) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1153055660595642472) (lf 1106053)) (node (lf 31338833174565) (lf 107215269593152) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 8855247890182446678046) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1130494776001740822) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152083120300038) (lf 3391835) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142328850567594819598) (lf 6198817656675055681552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079629) (lf 9371954888128416448552) (lf 16175079629) (lf 16175079629)) (node (lf 68726792429613) (lf 1130537660177088582) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956877) (lf 878297594512916496) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 123155906297886) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 9371810779537410097204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306159669) (lf 134149814779916) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 86441664369572064459407374) (lf 954870333990141982) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 123158187999296) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523603999) (lf 963882478765523020) (lf 8523603999) (lf 8523603999)) (node (lf 2056435) (lf 1153055656166457382) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3408175) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 112163273244748) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772246155) (lf 954849990743326750) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1130537657895387172) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7379472327789397770256) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 963864886579478572) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929839) (lf 1130537662861443182) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 139649252048936) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 7822284278442500816950) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 134706416615604) (lf 17181032462) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 352291) (lf 92369916461096) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 1080987063925211232) (lf 17248821471) (lf 17248821471)) (node (lf 1153061709118619870) (lf 17181474884) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 117660831416406) (lf 11745468587) (lf 11745468587)) (node (lf 15906480269) (lf 774711502937882664) (lf 15906480269) (lf 15906480269)) (node (lf 108807456308923179341512744) (lf 16845946950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11611021453) (lf 3506545) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025331) (lf 7822239221555506102288) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 7379562416274619760686) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943791) (lf 7305658325498614562824) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 105564793733166) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 9371954895824997842998) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 127553416003606) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517145063557) (lf 918841538044854318) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 15033368672) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 86871082516496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966907023) (lf 810740300225347624) (lf 14966907023) (lf 14966907023)) (node (lf 7449960491) (lf 1130534360702631992) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508503) (lf 963849493416689680) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 8855446057362144362542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 1153029265873731592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782145159) (lf 1335420) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 12080578612) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1144019866925105216) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 135250937036836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7822176178857304195102) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1130531059349127182) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 1153056756886061112) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 954873083104755784) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270217) (lf 7527091324072197799966) (lf 14564270217) (lf 14564270217)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 7084261372214724771856) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174882961) (lf 9371729710346070769708) (lf 16174882961) (lf 16174882961)) (node (lf 130307900154029) (lf 1130533263338471512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187983) (lf 1080971122617221136) (lf 1187983) (lf 1187983)) (node (lf 1107986675685277862) (lf 139648580960286) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 9371846808334429126708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 6124994650483552600078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 122056462221454) (lf 1080971123556745246) (lf 122056462221454) (lf 122056462221454)) (node (lf 565315) (lf 139650862661696) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 963886876543598676) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 127555697705016) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1008922877850550356) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 963857189998084126) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1130504672680280102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740152582155) (lf 3195245) (lf 24740152582155) (lf 24740152582155)) (node (lf 1482805) (lf 774698309066784784) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 9371954890327439704108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584177088541573222) (lf 140754334679156) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 7896107283534492270646) (lf 123709622509769) (lf 123709622509769)) (node (lf 134705476960436) (lf 129752305074196) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1400995) (lf 819749701120606252) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 117661971955796) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821465) (lf 1144037459111116896) (lf 17248821465) (lf 17248821465)) (node (lf 141304291786976) (lf 130855172161606) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 123156242071648) (lf 15772016811) (lf 15772016811)) (node (lf 1663175) (lf 7379481348182792060968) (lf 1663175) (lf 1663175)) (node (lf 132506789404841) (lf 16846258284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472325) (lf 3162487) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 7896071233846752313360) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 864786794288775214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718383) (lf 108860778528776) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327047) (lf 15033720928) (lf 30238650327047) (lf 30238650327047)) (node (lf 417835) (lf 117659421818926) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 918839885421969472) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 1153030366324899862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 107214061633582) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 16107143280) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 17181818990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843405) (lf 819747499211669544) (lf 1843405) (lf 1843405)) (node (lf 16040943787) (lf 1130512371275055172) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 79173159682064) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1144009971320422446) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011731837160) (lf 8560262102494514708488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870385950048390) (lf 17046683715) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 954873080219074632) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077785) (lf 1153055656032239652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100616656707719) (lf 963877534855512118) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 756691607138664478) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 1130494775867523092) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 8560262135479863541828) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p34690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c0338061215541be1d3907680130194033800920de3e1a844c4a50ae141be00482f10216019c030906f1e56017c836507787a211f41e7506f8012019c0308f2b00120bc4033805f03320a6472b908f06d13d5e37e8fc480130194030805f00120bc47ab400980ca01840048f4a968316142b8400980be18f4004808b00c211a41d480bd1e5237d420083e908be11942868571089a2e8478f80c51682051e12b82808017002c00081468ffb23dc3fe48c38d8222d447a88c2a0d7117c232850d0ae13d4e40a88b69e3f184402d83cc80130bc40318067001241ac7a9806300ca018402f908b1e3d41ae00482f10216019c030805f20da41ac795506d833205e40148108a0d70bc4004805f00c201947ab4f1f88d23c7a0a3c14720da14e240ac8f710293d5e8458f4b88d23c92004c2f100121fba78ec7050ed91fbe045810b00c60194033806100be42ac05e87ef1e5606640d88c0b131f160c0c547ef875211a4792863d0fde3cb4434c507080e0fa23f7c4691bea119422f83a90fde0fa42868571030e161c78e881b896e2e8a3f7c4691bea119422f847d090e0f7c0bf8139026210f42b88f1d04be095c2c384b70d5a2ec421f8f30881304cc1b4400d801e0034000840708123cb479785ef0c3241ac3bc80c50cb222dc3e7881510ce072c1dc8f23096612dc25a8f1d1e6604c402b82e502b11f663ec881a8b73022c085806500c2017c1d4845f08d211946fa8f251e4e3cb478e863d096e0fa427385130a1a3cd42b8877d0b7241bc21c843f09423cc43f786f91e5d20262f7865920d20ee23ffc8c911251fbe2f7800f001600041dc886710d61f3c3e988910ffe14e40a187851e751f9683b8808887b11a485443b5a13e2022063c6b30549002685781a3131e0bc405e806300ca019c030805f001210f406381af076a095c8558c0b211e062c2b183688fa3060484783df1cae0da21dacb051692060c2cb90b4818f0bc40d780c704ae0ed484490b717b50ed63ca8f5706d211a48478f52818f0bc45828b510306063c8568f568013022485781a3131e022c05e806300c2003c0048001018e0ed43f787d110d20edc2fa85f91e961e448498b0f0306063c0d78809174e1f942ba8bad11f21e6a85bc591030642d60c790b390121f94858c89d0b6142be0d1898f05e2022404580bd00c6019c030805f018a3d2c8498ba10b12062c60590ab9ea611a4790509380c2018c17881af2126060c2cb818f10121f9444e806300ce017c23e90ab176a11a47a985b1181615cc0c550ab80c6019c030805f1e423cac0c08407081242aa7a5c05f00c2019c032806305e23d2c7ab90930306063c856c80d0fba210c85784691f0d3d5e3ca8f211e563c940c0908f0b3e144c1b4829b0f753d2e02f806100ce019403182f121122ebc5de8183031e1624406818b0fba302c4218f531e963864790840708120a647aa8f5706d241ac85650af8dbe168c14c87950f761d041b490ad85560c22855cf2d1e5e144c8358f34a153119c152506b8ef2186483550a78f2a084c31b863b0f75428631d8210a12b06f4109508f826e05e2615c44f0509302e098817897e30694586498fa12a0e041bf83770706022404580bd00c6019c02f90a11856263c4c88bf118161b7c3ca908f018a300c12b82a505020da407f81d3006604dc2348f52a14342541bf83770706022c8508b57167e42645cf50a58dbe428e08382a4a1430314847509f9212227284ec153029a00ca84ac05f00c6022c044909507020dfc0d18b07017a0e041c190890f2a2c14581892b124e095c84686df0502411c15283690732074c58480ff16360cac01981371e9d426e2ee8736a1331b7c083908784ae0a921dac00f0012000406390870769425e2c284dca12b0e0406281a321272c4423e8b0ea12341ec2d8508f972211f45c7508d8f2a168c36f87b8a11706f431e8212a113068c58f508790d2238c3f7508591921ffa460c8e31181420e3828734a0db41b43fe508191ee219a83fc63d042141f644e888b9212222a416c8fd105941ee814889ea0f3222c83bc90911f1223e453888ea0eb1f744465073963e41c60d18b9e90db21b444d8818a0df003c00083b50a72219c836c8f711211ed63ca87b4a0d7003c00085ef076e1964834c86711ee22da66bc37d070e335a833c72106e61e7a832c64d038a3dba831c6790d51234e46986e6a0c320fc47788fea0bf095c151505d8c5a19a282dc2570d4a075414146738b961da2338c6710b9619ca82cc0bd20af1a1482749078c661da2469c9071212233a3efc7df11a5415680f88f8a0a70c941b182a8a0a306fc0e08368a09f095c142504d886215c2825c64d0dd1412681c838e8ff3217c08787e18fc21fe2823c1d1050141161d583ad0ae1410e25184f691a3234437550418d2209ca81fc2b1207b095c1b4503b8f1e0cd4390838f0f3a40e68148858a06f18341e75035902622ae47a881c90c30e3c3f1c7e310c11f2e3e588ab0b9120e646a8838a0670a544678835921220d2818c131006540be25284dea05b075c124502b8dce1e84468c8d1205323f447d502783060dec1c98195204b215c811c909101140864878811914e204280fc909120d40762e488b511ea22aa80dc393072f241c4848856872b0e5c1a783948b6b060c2c8837b032516ce2da854b0b65) (ReplayFast.packedGroup 6 0x163c83b519b8a5a2f12008c61f002122fe47b88bea33310b42b8481d843a0bd440e8098a32f013c05348c791c6231a8cac04b014d105e301841691bb209c397885511b9464e02780a291c3168c822441789a6105a426c909109a0d82008c6750eae238447488f710aa22b440385c90022059a8b2c62f22c9459e275916690e300e4438516787420874314916723230bcc8ac518f8096028a8c6c1bd1949139602580a089c313842af84e4a30301c48c043cf874e0f3a8b3d14d07b5159e2b585670a29219e43388f700e2459a8c5c049024202828c4c0490242028a8c3c2f303e9116e1d3805508b54616189834aa3070a2c3605181a2ae453404cc1b5013145fe3868768a2fb12a42b8517b87420bfc8969159229b453443b51798c4a0f6222dc45b079945de031809488b311642258570a2cb180c8b251758b3a15c2438c8711fe545ce47b88672275435686a8826a2e3019c1ec516f80ce455a8b6c5a30a190c5e18b8368a2d7215447448f591ee22b42e44211837a084246fc8f511bd45a631784030c0619ba8b3c8731fe5439e0da80650133189c8734097812e000404c5165880619a28b1c311042145861cf803d0771105e1d38416a27b44f4353515f84be0da286fd0df10cd457601e913aa2b706d431382ff03e9105e02c8416a2b306d431481f4811318c40444417882e0f3a8abc3a10c4a13a41ed51558b7e151a88cc2f30f020b2c40e9118a2a744e404a487190e223d43f38094a2a30924595514fa10221ca8a6c89b1049452e31987af21e645262ee86e08a0717ac32c44fd8a0613f42b85147a28219628a2c65922870f648a0d0cf116944fe354913d8bba1cd289dc39f0bf212d41dc51398fda435642a887907b10f5e1d083d68a3b0ea420290d48a37146c2b2851ca26f129428c51358e0a18342f35133896e0ee2898c54907be150a20cc60d09a2106281bc3a7206d44be01e8094a25b189427883daa25744340339129917a02543f5c89b0fd5449e03a80a6a24b18e403c83e8822b012408a90fca247180433750c38366430a890c735056a1ac288cc1b52231447e0268079014d03de0bf817d003603dc05147f191c61fc288ec01b002e05e288dc01702f5446630e806d03e9445e0da812b05e607d40b3882310072324401511583061e442c783890f5640840c9507f8b3a0f7c28a4ca5810641fa650c4130c0619a239cc1811a2a0dd4650418186de0dac1b68ca482fb0604011817c86670ccc39c51138376014c0f0473f86f616442a7473996ee0ce45b646b18e7e173c39c46ad8d62173435651118f1e15f406290bb0d3209cc887c901105f23544174d658e421c946b2483390c620ca886c61b0cb1442e30881e8899313242b851098e0a1cda883c7050c1a1cda882c13102f5072e2e585cd0dc100fe0d9803f04d6072a881c13102b144060aa82eaa1ff02c408450fd8162039287dc7950f851dbe82883690e1a0af23b5c76b0bae1dba87cc1bd042718ec10949119222214e1b0886310a543de486884391de210a87ac7490e8a2e32879c6330f5e1da2878c79506d143be3b487670636145a876c3130a2d43ae253871091b721cc434c8f711b51f463e88868a1d306fc12c8032a1cf0bd40fa5011804a179a7f9c62907b30e841ec4fe99fe61e043bf8fe89fe73fcc3c29010a1cb0e8403883daa1c70ac41b450e1837a18dc2f34ad580e64302568d0e115aa1c7c56850e18e421c9457a50df91ee1fa286ec8ab1169436e43888f50fcd436612b82a0a1af39e41638e0e911323bc444502b8f1e40aa20cc3a70832435602783cea1a7179c3cb870b0ae123ee315866a871f0de41c747db91f61f6c44f85ae91db23fc3c487dd8fba23b2868c5790f350ede1cf83b6a19f23d443850cd85ea31ea865c1b303951e763c7879ca19301d405150c7848a09340fd80a28f371e3c3cd50c58f2e1c1c2b850c3858e17c402181cc909317bc1fc8658903b0cf440e88f51091430612b80b7021142fe2d387b88a9f153c2d750bd8f2a167c3b187b68fa70de43e950bb86ea1a643d050b986de15e42c690b78b62153e1c98447914a229c42f44438886153c22350b58aea14b42d550af8afa1a3c81544f789ee41d440640ab8376013430782e10476079a054c0ab002e02a2856c059079542ae25684690a2d1f3e3f487cd802a1f3c3e640b5816a112407250a98a1e15c283bc5b10f5a3f4e80f889c90d33f1c7cf877d1fa51f463e88f9d0ef63f3a3e8c7850ef23e92045c603079102260de830f046e0842006c3a910d1002683b806500ce00347c3800d00ce0184795805f021606647a5800d0012022404580671cae1f4484fc31506d13d2e05b829902111f46593906d03320a640fc87d116fd0036006806500c23d2a404c00f00022022849c2b906d1224e158831e8fdf01640ac47d386de0e4a3ddc7d3112614e22dcc13102fd14363ca87ba801b18f41d480090112022c030808700be11a46fa800d1e5210041f4845f08ca14342b8844d1e3e2dfc595830f049a180c2c383c8801b01842348df50c7a0ea4044808b00be1fbc845830f06363cd42dc800d07d116e6232845f0a0e14341ef8571030e16e23f7c0610116022431e84690752017c84983e9001a3cd418d805f0302068c3f750938116022400483df16fe07e4595484b9192212a004c00920ef)) (q (ReplayFast.packedGroup 6 0x499e302866aa3af12f48eb52658c22104446c44cf80fa133a931c61d0f0a2122930c84d105609ca92fc05303c9493e308924ea4bb1bcc650525b80fe0c3c108525980ae183c17281e6a4af184402d83d0a4ab098c1b452538cfe098a928c13105be0562652c22f1949025e0048096a49f016c1e744ff88be13e627f84f90ae1480e1469202a49b09e41b4524b88022362924c5bd0a81491e301841311b130b602c8c2c91b3015446c44038c06100a23bc47308ed491616f81e68bf70b242fd52438c0219a2920c5fd076d17ee2fd81cc87b30fc41ec523f885e1a0a91ec41d0ce1100e20183cca47718f41075239883e48da08dc11b015148de09380a8964f0bcc59352358b7a151a919c3b720d2195a918c077245f049c051522d8c1e079a915c127231d48a602383ef039a3d4c886522785620c82912c55d0a31488e03b80a6a44318140f2521f894a45d290dc0470bfa486c163921d90de1f640e6521b896e0ee28e7c62b239d486602680a2a42f013414452158bfa432c43683b8a427084410781e7207e0792908c61103cd483e30881e4a41b226427587bb8f7621d2905c59d0a29482640a81cca40f0134050520580e6028a901c61d044207ca900c065044246aa8ffc50d0f7d0a7e14f90ef8c6e4252267c29f21dd12be257870d0279131e26784c6913301bc44c51fd8c760c6c78e51fb84fa19f48f551f98b5e214444f51f785620b9a8fac63b041d47ce12f85e6a3e304f401951ef89b20f428a2c61b0bde45128f6c67f23d702cc13151e9a0d2194a8f3cbdd0a522f32376c62b0bfe1bb433551e58c0218b433551e380ea02828c3c06d230d47862948a8aa3bf0bdc2768b82a3bb433c7f951db829e04f28ecc5ed0f0219628ebc5f9077147562d2819ea3a7013c30183cca2d70bcc8b551d1856604f2400c7fd1001473e3788668a39b08e403b80a4a2230adc09e465da2223d9a32dd14f07b5170e32e85c30cb540de45a8652985b136481b4c1d97e630741988c2ca39701e485751c98b4e067a8e3c431017547067198570a37746442f78045116e42041dc51ad8a522e928c8c5ef0cad45ee31a83e8a2d73fcc8b3d14d22b144d62ff8668a25744ac7f95133819200ca896c2f10ee144ae43c882703e544467b7821f1ec543be31b820ea17718f41f450af8c5e0fa2853c63b21dd03de03d80f6a0db0fdc89550678f1e42ba820c61d23752076032881c97e301c48b3490986ea444247ec07b20d923be0de90a691cb1e642b848e386ea410246cc3a722d5235603f91c091930fcc8d648b3874e44d2458c07122f522be1d0912c914f01c48c8433387160cca452c78f2175226e0d78bf0831f060c0c74195830606523d1c78f0f4507260d981c8839f06cc0e741cd836607321d9c39f07650eee1cf83ba832f060c0cb41938306064a0c8c183032107de0da81f687b70e841ed41f3836a07ca0f8c1b503e11ea63c887a88f571e443d547a78f221e9a44bc78f20cd1e7e3c7879e87bb0e841ee47a18f1e1e823d6c7910f59218e1fc9132908f218c42347fb90c61fea441c8a71149215645388828faf21543eb47ed90aa1fb2427c89b109d005644d801490ef226c43b480591362012440c8d5110120a646a88288fef23543fb483f91de20fa381c8fd0e05214647e88508fab23f43ea487f91fa21fa2adc9090ab521064848840912b2324472442b91c610aa381c8d90e05172645985c890fb22c42e4487b915e17222adc8950ab5214644b855a885721ec215484f90fa10aa1b0c85106c11f564278360802b1f5400a47d78fae005289fc607227d471603a918aa2b301c48ac516f87ea45ba885c1bb221543ae3cb90ea807f17dc01f4ff380e23fca861c225218542b61d390ac81170e9c045400d810200327a5c07d1e951c463cb871084c706fc13147b78f2a1eda3dcc7950f71083e0de820e841b06f410641e9837607a20f3c1bb03cd078e0dd81e283cb06ec0f2420b837a082a1e5c3a707950f461d383d08d071e6434143e987520fa215ec1c1057912c61d684b083c306ec0f043cd874e0f321e4c3a70791428603f90a0a33f168c8cf48f78c7223da044c07f011142fe3ca90bea117020c8454f1f874e3c7a8b5c4510799451e1b1831e87ab186c1d0914707a943761fc916a83eb18740da90dd03e9470e372865281df02b40775133808a44ca892c40d07521414892445b8c12116a8e0c1312381209e42a8826a30f087c8c351c1863605fa8dfc30b06d146f61cc81b0900f1c0427882ff100d135e31987af09ad435630d90d4a2d7011442490692265446610f9118900f059c3ab916b100d46ee10f877b0132437686e8658a14306f418d90a0a37315ac28f51b7837a0c4431d820ca2c706f48b1488791fa221a899c39f0bde44ca44cc3a11131135e8a487668993135c26451b5836a0a340f943b9873e0ee28d9c1b503e9461e0da861d230d44e630d9138842701fc0de831b042546c63039082a35f186c1ec51ad8bda1dfc8864ca5837a32928d5c039012946a607f8032913313ac1ed488d89e6156c44688ef1131469e1cc834c994b0c3c65251a58c36450a8b1c63b22c5468e33d8570a34309f41b4519f8dbe143286fd0df0129131e263857088ef11dc2b848f78752020428983e8915b1b042e488c511ee22b288bc06d222d46762c284dea0ef) (ReplayFast.packedGroup 6 0x4ece03a9104a5b30dd496c51fd8a1247f2457c06f115d40ee1b7903a9fd33fa43b9877b0ef23f9a907c5a5276507a630581e8a38718348e151d380b6483a20dc41b23a542ee04190baa217016c88553c78712408c80f85972776064c3a0815b0a314c8e0c58c2d26454f162bb85b0a7873c7c22d8280a783170425053bf82a6062a9dec7e30fa54eee1c487aaa77307e418e527f8b2649fa9dbc36d07190f3e1e48589079d4ed62cb9023203e064c17b87aaa767041c0cf53b18c72142c1f453af8b1e16ba9d6c2b325254eae0fe86cb20bd4ea63de87b8a74f1f2484653a581ae40fc2b1818aa7471f2485f4def9bde15c23d4c17523a913de27b81928ab3407c3d687a90ab20bec42653a1865a0e52766cecd02214e7e2c887910b6241dc44e86b32046421c9cec0e703294e6e2d793999fa61eaa821c52320854e5e2d387b6a72b1b3485f539386c60744141529385460a940589292a50b4a14174539186de4a0a9c7c07d21f14e362d481b0a3df42cc0ca51e985ce052c87441e980a609fc0f4506d845e458a1abc60726c10c1e01e85ef0c36025483687e90fce420486783b90a4a4d8a182c30706ae0c128e5c5ef22ba1dfc8f451c380b247ba28ec5eb2385103e8e5859d081e180c28e91d30b0a12948cc538b808e17f41dc51cd8b0a19b6216921e847318c411c91cd093219b29c4c5050ed544f6303913ca70f16ec3df53858c321dcc32c53838efe19620fac2f303e94e0622786a6a6ff0c84845512b80e244aa808c02720214d7e209935ea25718a4895537da28647629bdc5ef076d4de62009376a12342443d05377889e3c7a9bac0530c1609fc0f247bb8efa1eea9b9d03521954dc60338865219e0f629b7c123009202929b6c59703294dae2f582210cad48ee041923aa6d320bc42e4bf187ea2fc29b3c4eb21b54d96026922ea6af1824027841526ad41862cb9060a137426c354533580ae4cd204bc037012d4d8e03383daa6c319e4870535f8c124d5a9aec6190ef219629adc1dd05014d66304841126af113c1e6535580ce088c04a5353843a02529a8c82510ee0f729a7c2f518dd4d3621f83fd076d232e43b88caa69715e4994c59126514d262828320a68f0ea423d534586f60e423ddc4e90f76455a0f1c2e103c54d0e1d683a90a2d4d06304860709b54cfe2bc90490f414cf60df81bd05414cee0b6817300654ce628d851f094a152299bc4a50a7a137299ac2e526354cce12e82a4a663163c93d932f9fa616ba6b4c58d0b1e35a293dc38324f51fee2d9810f0ff622a2996c08f02250f3e3068c2d079e4cae06f818aa653065413bc3b50b5d09c613b835304e14c9e80f902307124bf40ca86b301ce11ea8dcc59d237211ea992c4a50b3a0f7c29e907f0a2e44563a0815b22294c8e216845ca64307e4153531f86da4b6a98ec6070d52177439e531b8c1e07a298cc59d07ca11ea98bc6df054d03e607c86d1054922962bb87db11494c369868242a62b07e419153138d9e1ee2988d3111a3a0cbc6825311866a0ca46a1530fa28e0a8a986c60503d14a5e19a9296a5c71c841ba86910f3a23fc480883f105e4b8a985c7210e4a3602984c63b04194c1e2bc8896a60b09444845303895a04f2980c07d04154bfe47b90bb063d222644488fea5fb0e242cb87aca5f719347ea52f98b3e1ee297bc435017545262eb9148a5eb15f43d0526184a24982488c7910e8e0ab448887aaa5e707ec1028348a5e31c2c25852ef8e1a04ca976c0e7018d4bae426882b04dd4b9e9738294a5d3168c3dc52e7902220ea972c4450aaa16aa971c1c504de0d7c16852e18f5e0c7a96fc5750a5e16aa96ec13f098149ee2c7927aa5b7094413952d98d3215f43d152d78afa2292169c72b05a54b560fd8032a5a707e412552d18a4a1c7c3c448899112130207ac43501ea02ea967c20506394b3600a887ca5971a8434e85e6a547164c95152c986fa1eaa959c72125654b1e1b9872b0f3d4b1644188f081ab074415982e68197035406552c384ae03e436f82a4a5831af43d640cb819600ca95fc1d104854af615882eaa5771d040ad8322a57307fc18e52b78b2e49f295ad0390f41110693b8440a1ef43dc3d552b3855a0b4a958c1eb06010b4e1b982d30f3d2036421880ca55f18dc10652ad8d9e0a8c03e82a4a557407c3d652a9856e4a9e254813ca54b08647c548f38fc623ca951c7450f554a86140860b03cd4a7e32686eaa53b23443cd50178c9a405a94dc1d105d14a662528516a52f1c943c4529583da0c02949c07d00654a4635e88d281b71a8c06d828491a7234c3d6528f870e0e24606528d8a5216ca830c3890f5640840ca42d3a0c20b4a945c90b251340a444b528785da4a161b18282a50715ec38f879ea50315542225055a0aa1e7a93fc7530f5549f61c1927b8e8e1eaa93cc2ad1099223e447890ea4ef2154481478d91fe1f743c6500d8e3e403293ac90111021112939c28124e3096c353526f8c0e1cdc2ee86a6a4db015c0f041978712065c3d5926b82b61d041904f4d83f20a8276bc10f1d9b1fdc4074ec99e9a3b34038806f1d913b367a68ed700da3b327a6c06300ca019c7a650db80ca0fd4314809521b60f6a8e5c40f239521b602385fb10da44ea818c07b206104ce09982bc853f01f414f4097812e02521b0c29510720d82934c6f30cd9))) (q (q (ReplayFast.packedGroup 6 0xd2c35b4ed59da2086c78146b7865a042c15f83bf0362042c0548b61170a2cc45ed8ba703da1adc0478ed4a993012c173432d970a0cb459854c7811e2e9aa62c5a7053d530e159813105cd530624380a8a97f0dbc3cf54bd8ec61432a5dc6cd0a191ece3d98bd6a95707f432f94ab054d52e63648368a1471b4485154b79e32043479b5483a90609b2a5ad45b0ab152ce0e88288a9631b6c36a9442a95f1a4c6ce54ad885a117423e924ea9374c7c1b6882d29354da69b4826c99530e4c654836d197532a61ca8393065e0db465454ab822a092aa54c25f0d05155e81180ed05f2155c0ca54a783ae0b9aa52c1d705dd528e0e182e8a8c31b6c151863b28010a7ea30829f28011ade2d392af28c2500212ac2550d6e0a52974c6cd25d14eb663280ed17f105261b193ac828b05240028144a9434eeca4fd021032549ae9dd926b03255276927855f0ad61172a4dc859072552660e0944690c30df443052eda5fa4bb49b6546b8f32096c1b442f98306408c41a82f9109950b62c4858728d515662cb942c85231564148543da87a0442430c8f9120a4ed4430549780e60292a4ac69104a209baa33d46719ed1c2e071870aa9270da417381dd21d1524608787e11061518e0819462a903210441a81ed065a5202a47c073048552361c28194a35304148d4548b856640f2a29c10128a552263b18320a90f0efc5cb44af8566052c09e82eb095e12a439a532b82a24caaa42cf2726023e0aa41c1c305cd4fae076838527d5211e4238904a9034a541af828ea8ff43fc00b90fca8fb1c4c3cf547b818a3c52a3cc8b30bce1cd42c390448d9309e4364547780fe083aa3ac73505d551ce0a58151006551c639a82eea8df2f5c1978b84a8db0d8c15143bf890e0efaa2dd0250725514639993f4a89f4f9c5da53f7a04a06523d9c33916611a2e25e91ba877f503c5b98bdb28b61f249fb87c906de1a2ca18839310b240a43d992f528a20efca27546b9b364e446c8545186de50c4a06d40d07254fc633c8282a43b0d8c16c82808f6736dc6a8832f1f4d1a2e9f887b30f921e543ad8bd50d16487448287e30fa6326c9f38691077e3f7290ec36f25ea51441dfc3eb0d5a418c2f4860b077e17fc90e468b856241441b4825b0c660fac1b788b30d1651a648287e30fa62d82459c2e905d6077c0c390450bcd1a2e97a871311661e743cf868b0ae641142f381df0c024872a33c0ed18854fc63e493f0a8cb052c258546381fa00caa30c21311de01f48e4429f853e23bc03f819ea8bf093c1b4545d8b461edaa2dd3a717b551662b99044a3e70d8c8f954579796058458b545586c60ba2a29c0fb00654d1e1d59346a09b1e540cf8187209951467ee86911691413699d850f2099513e7ee8fa70d2232a41978cbaa89b0ba4175805703c948767bc8fa71f6e3f549208047044a4872a25c691196151266cc93e719711a0e2198682a427095c82f82a5209e0a0c0de80b100fa07440ee9213207a1764a23c2b30065511612b858901c640f414382d90315510e81e9051056a179aa20c57d0af63642973c38525cd0be614782f9031d1c2e2c4818a885f162482890450bce0ad43858369085e15c29fac76127e950fe0fd8101054d50f63f0885ea81f2dcc243940ea8670a8ca1982a4a8730ac4a1c442f885e10c4131543b8f2a14342b886390e16142c3b654398f2a1d843ad91f3a0a247cc1b4543785560d8c18081eb055150c61bc9430860b4724153815b03d60c12a1ad43527ce0e546cd8d9110b240a49c8543586de32ec6548cb306ee41249c8543380fa0842a18c37719a150be15a8368a85b03b40ca542b99f203b462254298b9e172c3b65427856a0bb29ead3d505d950962c3818aa8470da4828825b0bcd508603f88eea83f077c144541da08a43a2a0dc02902fd506638585e6a82f01cc8e4540fa81e2e5aa09c1ed1f1d503ea09940f08fa1ab2a0ac0e31b31504e1b783270f92503c1ca885920523f74a0992f50d2211f4658541399724f9c23e8d988cff42343ca834b03620ac42d39397217e0da48c2867f033e504605b8262a81f0dbc1938395281b21648148bd727fa4a0ca05cbc1281316149ee54078a7a4a62a02c28328070b541b454018b4e14329ffc15503154ff65ea93fba5ea2ed29fcc6db0bcd4fde85f81b0a7eb1d6c2f353f3a72a06c29e8c69927a14fc69cb81b0a7df096c91f53ed86ee41229f5c59503294fa60718284a7cf0dbc96b8909120a0d649f2c7e307254f8e417931ea7c305842ca8192a7bf07449c982ec91a31a3c46892f4a7bb0554071818aa5eb1a3c97a53db83b209329ecc25d1e994f5e158929aa7ab0d8c14353d38d223f729e8c0c504e51b260c282e68d8b1b1436485e6a79f074412653cd83be4f2e12b8282a7930f7c28d53858d8e1b2c2f35291870e4a4283bc79120ed0c1e1f78306a3970ffc8e54239884208e240dc3fb10354dae30e936aa67f0dbc99f535380ca4d4a9aac3f526a948a62fe9228a28b0fbc8a243cf8c1a0f3a960c3872581410e2c690428a3b185c28e52e38bda4e121ecc06707b1498e19b92e2a42b087c931520187fe4802901c065240546b602392148f2714cc8d647038f261c0a215c3a30855213e1d1884ea777165c9dd527f870649fa920c0472481078e30781e2a58f15ec963515d87f645728ebc04523ad) (ReplayFast.packedGroup 6 0x15ec0ad81910fca1e6a106c1d10736083412686310f624a6c173950328d6061414486f70d4e11f492147b1a1160744106824d0c62425403f802706c60ad49c990470bfe1bdc9b080e3030a0bbc921913d0f7e45b4378c76d0f62501a106c1d1037a01dc6c490950bb24c8c823836323d1055e26b839b0216055c4da820d05621bc431895031e691bc60ab84d716c2042c1cd89b5041a0ac44d9807d00fe0c84459950b0de126ce085839b136a083415894df2476083c2ec863b0c6e0c844d98f2129720da47a590e90296062c63ec55d0ac211ea4d9c15b03d64eb45fc8385031e203c41c89b31bea517c14749b397f2042c7a5950f06d21bec3ca8c9329de325a106c1eb041a4c2410593010c6201fc5b08c7d2a1626ca79ac6fd0cd51bc676286f11e4d3c866e88e530452396a63ecc7d275a3c84a4282f71e69055e26b94e10562538c26b94e1056248ec03f8199033605ac10785d70bb2172c31b8f0b29260da487481dd02ae532639a82e8a987531c5985479885a11ea792c3691e1715bc23d49b580ee541a4d9cec5290a1bc61148f2e89af0e6c26b81d1048609146c481d113664a6c1738601030a05540a5904705121cd40df82590dee175c2f186f0936736240e0836305664e4c82385ff0dee038c06686a70bbe1754378c033013a19a2288c07502f1135e5b0810b2a120ac418e94c9063e0e6c0d188b3136652e4288807b02ee26d426b8edb29a6043478644d7aa321bc426b49b59da63c940868f0a8de3087410f86f12a3126cea8b8e528a230ac4a3594df20a252e41b4903713661d743b2816f0a2243a42e89478936705ec88294c305d6077c84148b3856251ac3a089b513664eb45fc9061192e1e549fa87610eb61ec4a5c81df2a2a22caa8cc21d1d8a0a3477355179c7a08746e855158c0e0a22a84cb612a122e12a89c8fb0cd65446316850caa1f430487f8284aa1b47343b55509aa122cc2a85c0ed162d54260f694e91f05541e272918b01420774173950586c60a026c4c1d1009601246c44ed59daa3b62a81c1df0c020ba2a80ce7d1d6208a46f254ff86d215bc05d54fd870e36966d28b16a9f701cca7b80a08f6b19ac47d862d0f6953e63168768a9ef006408454f59aa22d841bf94f49aa3354466854f597aa2c5c6d28bdaa9e712c42b854f18b2a0e2493f8161293d35466a88c211aae53be1c28da4a9db0e1c95154eb85b20da2a74c33117ad539e0ee82eea99301d4a6480a0a9cb3e4c76c82231ec9538e190863b041e01f48ea54c983ba5322a70c20b260201fc8ea54df83ba0544173532381ba4c8aa6ec63322921da2a6dc22b172d53663fb8110a9af012414053fd9dda01dc9fe80a0a9ab041c15054d39e4e0da4a68c07b218120a612b82a120be039c359882926d9533e0ef9284a8d336946dc5445a55e4c243da5441803605faa06c2070545502e03b8210a7fb462c9ad46c7a79a1b1c365938527cb1e5ca215323830a0334a2382e6a5733c4c770810d1e5943be1268245218f01dc87c502180ee43ba6d2c6bd0ab220a681092fc877f05c495c422b871608ac5ec422da7ca2412115c36f04560df4116940c845708ac12b82bf02160efc41483271b4a074414194cd278651026d2c829064e042c15f83bf04560dbc116839510b221748148da49053042c15f83bf0456095c116882903a20a0c82380e301ba431c2ff86a70baa19a2414c829120a1f8c3d98394905308b44144da58fbe2f545988bdb27fa2e9c3ca94450c9e1a14375422b845608b41b7837d281936462c992c09af336dc9c88da484570afc08583bf045607446bc82b106824a6c173815506de51a4389879f0f3a15cc2be857b0d0a364407193229af308ac0e8822d06de50c4a058327072621648148d78a81750c4116836f071a21648148828a7bb042c0d84d79a7fa038c2c493dd178215ec3d0879f0d0a1c4ca2a828490530dbc5eb93fd2722502a115c7b302160afc1df80a9045a0e5442c902904561f246bc8eed011e2cc2115c22d072a2174414810b057e0efc5b08bd516622e145d381ed011e193c11554cd8e16038c16f8280a97744748f1547d84ae428a9e6c6a127995106141868506de0e5442c902928821e742c381550e26138c27084a50a8d08b6085822d04ae514685181b0a8830a0414180e30d0a51043d053ff81ba0a029efc6cf28c250ca116c22d17b13626823832d86c60b9a116c22d065a0dbca34834103a20ac4173815525361c4c3cf879d0afa15ec3428d9101c652ca196d46f286208b41b7839110b240a41b78bd727222f042c393dd02aa2ed42be87a10f3e1a1438993de845b08b43d28b31065a042c3e18d8901522e9c0478eec9b132d841b7837d072621648148857203e408c2ac8d88a06f161c9ff4ff780e647526c4c37d17ae2c5c95193910b4a2f2c5e0817507be501a116c7b3072a1ecc08582bf077e2cc4116832c9afb16743b194ba8de31bc47714d7985620dbc6c48d870f2a4e441b48d7d0b0e4f740aa818b1af209e42be947d05d908b642e882910b240a4158896312be2f6c5d38bd70f2a023c328939106d208b45e0825b0d9a168c0e181550a1a5144176432d86960cb23a8c74d0ea21f2c81b46b780fe46e2196c6b7065a3fdaa65d3092116082c03f851a9fef2cc45b08b8503da1e945eb87c30e8e3e4c9848ff68d6f)) (q (ReplayFast.packedGroup 6 0x1fdc9c88bc1206e055405e931f04da1a2434b8113011a073440b87d9210a051479c8e0103de213415785c899532f645ed8b852826068c5b0951904a224246ab87c302ae39a45cb8ca910ae216480f902924fe513a6d7d1cd1b5d513e5eb8bb517964e448e68bc089cb04f410644d789ca135c0c55445821611f40545413885e055c08581b1068a0e64a279465085e042c0d8833f170a10bc08581b107320d1419f94451662042c0d883992825519667d8c9b19f2319497485a319ee1ee4348864d1fba1bb47ea544f885e042c0d8833f142919ce38286730e6949ae0ba9488a09b129427184df0a7a116a447c88f09e5397625685709adb0544a534d6b86da0e4a518c59d28f1155e8118835031e0a3c0ad81eb063910be2178a310aae1f2269cc7410f0d155e2ab8bd898230614415c2eb1426431439a4557834630445188b612a320dd4128878f162e2f545eb86910aae20ac47c92db250633f605e8ceda06e2f022abc38501da060c8118557109a4fac0c78b8505562f2c0ad9488982310bc6088a3103461f12518cbd916c233b4a8c4a2f945e28c40194ced84a22424a934cdba08a16245184cbf9426497c1734c11885e30443df4c49989251a217dc18301da1564830880b101e1f5441c82fb051d30460ab8a15182232f467d8dc1188e0944624951498232854a9682b102ae326c6088cfd19f20dd425888f9250633b465f90368963165c1c484b0997f326c0c282e70386120467292d7221e54c250ad52b16c112c6811901f24d510be5ec8a150b1232fc1cd815727ba42fc9cb86330b4e1e54369842f085a173c2b884b1056242f4509815528c912c6a3784b0942b055c258944f1691284e173860f05d512c665f81570736336ca5695371a7242fc9cb85a71956284c50a87950b1235ac83185cf0c0e182c21682ef0ae205440aa814b0962518c8264d6b9ada4f4c6b54d39995635b46b5869106ea09443c786ad1aba3974062951b27a23c54389882b030a34e417554ad873632fc9ca93dca9471d0428f5483890e1522733c43508f532fe5ed8b61070e1e4465f8157073654ec7339539169209441b6839310ae2164426882d29460aaca4180c522020ba417581c3030e09bc342953d295a3672a9ec36d04a2070c1378685292a52b4a2455399ada32ac6b586bd2a72072c7ef553baa76055c5a48bd927ce549aa9dc39b172d54a6040817e997f2f6c5ec815707362d8465f952917aa1a44a9c86071fb9520e05e8185290554e634886bd1fba418c7ef4cbf8e2632ac65e8cbf06de1f4c42b8859203e40a43cf854b0afa4b0465884811971528e41694a30fa954de1cd93dcaa6b0ba41b481c3049e09ba603cc07193554ce1ba9282aa63031434c82708f47152c3d1552f848a093403b9094aa5b31240ab8b4917b62c5ca9582512a2b1564076880f242620e4a8a552b97b62f5c5c28b170e8e03b483055298e26055c5ec8b4904a2546ca93c481176954960f5831e85230e1c41a8290aa470df41c9552180f605e2a51c2ab294609b265acd91239a32d2a8fc073014134e615582b1109a0dfc69c551d8c961baaa8dc37525b2443c9e8551982ae2d226abc37f070e355aa8bc63b0ed154560f5828e8f9f1f3c04a54699b8251a46234c07997e301ca778cb8aa231ef41cd41ed83da0cc4a42550b844a3e2a624c385070e312292ac56f017210cc92a55098ada158c26e55078f7a4ba2a81c38720461562a37d46f1f4d53a62d39044a9c718aca88545f875a0e9c27144f78b2a13da952d45f1ede4a94771545fa8be08841138f629183066c0b8816b283922e646088b8a9c301cc03b82a0a9b70d8c16d82828f671ecc5cb54d5821a3b6aa69c27f031553360e8939305061b2414454a188de47227fbd1e31fee0282a4fceed1f1e08647bc549385aa09eaa2fcecf04363b4aa0bc1dd27fd501e0ee94d6a7fb53a45c253e58c6e1b8294dc6310cd5484e2cb838905620c7c459874102b652828f4c0cd0175406635992fc992f4b2c5fcc6830bcd1b1e1c48597293e4bf2115c2b50ed1055ea6d815704ae08ac5fc8345299a47a436385cb0baa18dc5988c970216121ca63834504ae4ff264bc6a71cd2484a363c345067e084401381bd04ae50cc363908d0dae2cc464b85cf03be1da414186ed17ae2f545c2864d20321d1c5ed51e987322fe611581bd02ae095c5fc81d1208e07ec4b1932297f3055c1cd822b037a2fe4103903f0f2a1efc9e6896323d12fe60ab81a304560e6c12b916d0f7e1b44843943301ce18ec5fc8b8517b60e049b68811121e4adc5eb4bf997f231228f4d03f0f2e1e642f34bf997f2308462283310e8e3e928b6c6df233e18eca194c97a7ca4382115c22b22da0cfc0ab905f0dbe325a8b6c1570736417c36f86d10f7d325e64b8bda90530e244144c97970a325c58b4d8988f2146a64bc381105122ce158831c8457055c12b94d482af08ac0ab88b3172e0d1419f930129c22d841cc950b1e6d22ce11588b3172d277603a9416916722cc0ab49b5a1820da2459c399067e0d1445949b383da3b4a459cb3116c2504c5c2427b84f60da23d8d4b71dd9135e02480a082af08ac0ab8b96841b518c8ea415797b2135c0ab81d10346083415881ff25360b9c38994df030a05540c3814b208e0a241b390e90d0a46c44ee899d208a28fc19080ed0b16) (q (ReplayFast.packedGroup 6 0x3bb44e5808c947f02340b583450732055c5a482e32a623c6477689cba31601cc03b899d8da20a9a3d9c5dd0baa1db216ec53d094a09d61de909682d72f6413a82dd011a0ac40ab810b221e06c43d9871302d61e542d38369049e26744e5951b19b5267608581b1274e1ecc367899c8f674884158817105d605440a58187030a1ecc2e8944d277206640cd8f4d06ce41123d9c03328a60974a7f416b856248841b7871302d6298c1be952310ae216480f90290f3e152c2bd87ad147e1acca09843082d70ac40b887c3227e3e9c1b487b304ba4ee46b6816aa44306f499e8199116544fe3e18e68a21f09d45cb417182e24b3a78dc7c51f4d0b7616e8275172e1f24a3742dd85ba0d8c13a808d0216514252dc63b0ed90b765ec8275011a042c52d87950d9e41441b4825d0362169c16e82eb02a2052c0c3904528a600cc8e4807f054d0b7604686cf2802169c3ca836904ba414408582bf0f4a521c0ab870505ba17442e58a130eda05440a5933b28a6067a16ec7050b4e1e5408587350b0e10c440b904505ba538c31d824a94b709d43e1946f172d0b768af895f0bcd0b6e3d794a684eb09d45ec429984ba4bda13ac08d04ea0ac48af839b02ae0a6488082eb05d205440a581bb05b61efc3ca836904ba0b74019820525c23c1a16ec5d11396296c52e8a3f0d521a4438f8fd885b70ac4175814b02a202341cd81a302ae544416e86f505620ba40dd82da853309d4158808d07360a64a5682990dea0e6a14cc71304ea0ac4046839b02ae0a643df879506d2093c78d85e30ba2272c52d87351c02443a78dc7bf133b3d64158919f2872284c39981511e350a660468f5904ea068c0ab9511133a0a627acc1bf037a0a8a4cec2b10bc617444ce8a630e6a484c0fc8430853309d41cd808d0562457c0ab82990e661cc4a55843085335464158808d02ae3c6c0a8814514260b9c39a80530e0a4cac0c5831f049e0a642ae856108f644c437e87d11212366a78dc2b105b6052c509952d0e6a07e4382831e9e0f0814967807b054d0b7615885d1133a298ca17944c85b746a4a18427597b202341cd82750f7e1b7c16d808d073609d43df879520a20b742c3903702aa440498f945f02910b7613a839b0f7e0b6ca8c879517ae0dd4828808d02ae258c5ea8bc10d221c7c9418fa31fb2240478386ad105e0514a9a814906c60acc96a42db811a0e6c13a87bf0dbe02341cd82750f7e1e54828951905ba0d8c15a82a305b6161c39985a3233e45b4822863b2a561db4219921e85b702341b182a501ce0b6c89085cb0c0250cc126808706ea2f5c5e0928329b2240216ed5190e2602341cd82750f7e1e5482881a302ae457c1b4824f04ba3c6c16e86a91eb240dc05e8bd5221f0dd434888e31fb7443c3ce4f598e6a3d643828fa58b3e143216ec5d105b93d660be8b85162e2f545e5869102c23d6278dc431227e3c1c7d0869117a93c1e9fe8b30886340dc0aa8cbe85bb35b4509860f0296523c0194275811a09d43688963011a10c40e08363056a52941518b3128664ff4318863b05b910c6a888963011a457c17582e902a2052c0dd843103b254ac12e803303f646a4153443185d2055ca268b312442173c2e593fd0ed20b767d18fa51f3e1dcc5eb4275811a1b440d1951112c6055c5a4808d073609d40e08363056a0acc16e82db054a0a8ca98807d211e549c0fe8769086248fc81b91210c0e3c6c78395151fb548fe9498049049a1bdc33194a9295510c61b182a5054601f415981c112c61a1434c8bb50b12051491f81490861549e15282a300fa2cc4a1993fd0c623c347b38f9f23164cd61138eda84eb258c0ab8b49011a54dc6b6827502aa052c99a948f2a4e54e42f285d30e6954e68af803304ba0da4a9586071cbd549e34c9526886300cc12e84312a56183422e548f83f6523c153553782ae2d241cd8b3127fa394c1b4824f12122ed40a2952d030a4cd47868f6704d61bec7d0552d85ce284c0f2427582ae2d24a9882e7038606ec509808d22be1c4c1ba952b2a5a093c3ce910f04e954c605e80c5031616245da552d811a457c50982e7037654ac12e8d6d02ae2d240858699176a16240c5848101c952ae39a85e7206e1204a55552ba6560a8c0fe85e6a5ab46a415092f725a9545617b8b84a94b54541b182b3054a46a40a894a4aa2b35b48af82eb05d2052c0ec91a90bce530e0fe82a6a2bf1e648af54ad8f7e1e543d78369294f0a6c18f54898dae1b742f35469894a14f42c283bd09b540662ff866b0baa1aa217ed01f20321e441c081832046407c9b682fd01ce213412782a4a8cb05c40b5c16b0065513e083920f24a601fc1505431854e4ccc1028032a85f07e49095413a772066499042fd8706165c9dd82fd03254cae3cb942ea63f014402982eea4a70a941508637042142262c29088a10b2f64a0794c29e7302dc92947f98ff20e526abcbd725462f2a67ec0e70f5110be05e8112811b2f64a0981a3085e02341a08327057e503c6ab839510b2217481487f717ae2cc49c894c719fa044a700c0bd206d355ea098ca983462e5a046cbd9085e504c0d18ca9057e503c046481783de0544136c049031507be4ee80a2828b1624995408d82ae10bc1938b610f1e0d2c10a94c5057e2e5c5a4895d12c22f5c5c28ba706de50c41c6825110ae216442e882d2052) (ReplayFast.packedGroup 6 0xdf481487910aa2031c5a445519b7a4a8c6d842cf80ae0a02162c0e30e160a0409f81c3059d05ae0b594af1979031e34881070f421e742a58551058a031c3d6506382160e2c0d84db19b623b660ba920e9aab0dbc83342918d7a3f7c80f8e6903020bec7ee829102d61a4465a8ca285231e446aa8cbd04a20a4265ac691258e32d46594cf787ca0212621c37d000634a467b8c4306d652d26e0c36f0f4136fe2c3921e9b7718e48694da58e8a405250acb97000628545b9872303462c5c5ed8bd9170a2f5c1b988429aa315f444b4a158e46068c50a4ca98e421e72624c6a327d1311e2e5860b2a5d301e029818a906f167476c428f99524f741478bd9000620dc1cd8bd516e62f6c1b98257162e20a4a56822f11f20a0497a80e3176920de39194f48cdb2f6c6d28b60851f000c1478cbd1b8231246968c4719f60dc49878d55108636f2147c003051e0e6c3918b4917aa1a447ee86ad0b122dcc5a48bd500061a447ee909b1fc21c846df8b4917aa1a447ee86ad06ea000c41b866d10862f5a336c6ad1cd2354c3908fe1285e4c743a2866c906f311461087210e8e50ba147cc070f1e0dd41478b6129fa2f6a3d1c003182a47cc6644361a0521e74162c82d0faa0b1413742fba0c619e4a47428f9b7633dca338c4307121564830825103061d0417d8d5106860a3a0cac69104a20dd43c7818306c20a5441b883b105a40a44089495032a0b143d1428f9016203c3ea883905565494147544b88de1ea265cc16b1b3a32f43498db882d705ac347944a82d705ac65c551183a65442a9dc1d5048954e603e90feaa6f182c35355358056009408455318b465454369850c8d771aec32186e8aa57150c2848d2eaa4f16142b8844b09c536a63928da8aa331a14144527986fe49e2384c7090e6d54562d185e727ea1b64286551181c20a02a86c70f095a0af2a7fc32926d9536615c831ea9ab07e441454c783f2417aa5bce6920a10aee3cb82bb06d152b6811901f25d919b63368d46a95717dc865c815219552a61b992f4917322e434d546d837606f41224d2f88de4752684cd2b1a5e34243a38cc91a521af4a3654a783a6038414454a58eba0c82a47c5cb0dc1521e6dc8d911b6151be67c8db70d7a3f7aa36cfdf29ba3f8a9dbc37d25630cd41c8491190ae407c95148438e8e210a486d3b7172d210e1c1832b055a060c2cb93bb20c2244448680e7049e210c95882a0a8bf1c143b4472386860e6a38bc7170e461722a28c62f0bcd51162a592c099fb1af480f88351b220a5467e8d24a0a707e4829544183f23d3415382db86c60b6a987c1f906865104408890f27764bf43a086b3261d51061a183890b2e272c0c980e702b650d6a1a8f4ca62b06440ad931527721ebca36543586c64ee29dbc33517ad3ce61bb93b6853b0a7479c54319f46426c7d0485390a624143ce542f873239a47f08fe32a1a19ca84dc6072135504e029940f8c0a079a9fec6df210d4fe678c91131ef14f863de908c9fef408c80f84b106c64bb214bc04b1fed0a4e14b835905251ed630087b4a7a718141444557870a155a9dad20f214226729b6c37707214bb61c492eca5c3095c970533d87024f8297dc8f9112d4b868b686df20bd484612b944e901b016c908430382c21654181880d03254b560018b72a4ef180439b523f849e2132910c01b004602828f9c0031a5e53bc694510f99f603b46234f27875a0e9c26d405180a601441734f0d9e1a535479350a38daa4fe284bccb128820392842c36905da09740eb80e49db311ec1ef84a08cf719ec23d4d5da14626740fe91f29aaf061465f4cb18042005c0724cab8b2e0e240c94a6387124ed24e5c38926d919fe5eb8bc10a622e9a217d11d21910c16221927725ad097e10f8ed882d71a646cc40c7849e031a0abc5a7020e483c36f919f28f211f447b408d84ba033c8e34003857e05ac001833f068242140ab816b00060cfc1a0810b0362023412f867f0f921b3ca0083111339097e085816b00060cfc0ab8341036202343e18eed0216483c5318ff7288a4714026804f0d5a3c647bc8fb71fba09ac21f8cb08007000c5ec40f1a8021d04182400382d6272c1a5810b03620afc00187c90f86503c5cb808d0d9e50042d3832702ae042c2408107241e428c4ce9435266623dc1b1822f0b0e40dc0aa80e508f60bb402a856b23fa1372001c08d211a272c0b58327021606c40018bdb02ae2e5c1ca8857203e0df4046913f20a20d2c083920f0b4a52dc0c48185208a03c45a493e703e60514067933b1aad07ce35693d31b3103c624090a30da226741b1825f046e08bc37f82ed0c0e1aba001cbd91396000c04687c902d60c9c0ab80f1072a21743fb8157090250d4217903681e3042c0d88cab0902428c6ae824f1211000e0b589cb0696085408581b1011a0afc7768235047609047c78f791faa18742f8818d0516041c79b806b03e6207c41088150fe2073400180f0933b041c4ce501996622ed423e94c699db052c9814a638902428c083920f0da2097c153808924b61bfc2e586ae939705ac0468399211a272c5ec4a3f8d66039c15349cb82d6068c1a2808d02ae2cc45a483751396531c58b8b8517b60bf447c92d708fa2ed24e5c15702d62d241a28b3107322f5c4e58bd50d224bec80c8fdc939705ac1a2839917ae28fc7f0871f19da))))) (q (q (q (ReplayFast.packedGroup 6 0xdb41b78abe82831e54828801f022a1b34a0081a1108e168c14f8d290ebe1d646c884e702a200d407382bf0282054442381d71b510506073818d290a3cec0cc8f4f00da04ac0b28801028134a607387410b461b8ca1487b328224cac3b68d290c2a538c81684871af240dc0298c9b8b52151c9528f9d19362cca6bcc5a90a8e1cd41e48cc915de3e8c7ce8f9f23963e6208ac79502a21ef42d1834b03ae1b34a0081151af206843a08847053e039c6648da99b52021c5774da995fe01746d482469b632d3c0628bba9b5f0dbc9c887a1168a1a645d84da98cce022a57fc0bd0ff104563de85a30696075c073829f108e1b34a00874103421ecca08932b0eda538c08a9037048e021c6648aefa87a0e5208ac115048d2af657f8aef25ae2af264dc5290a66320a423c79520a21b34a0085a3108e0ac43ad83691936041c907825d268e0c4c61094649b3b4724a32843508f6121c47b4c2182a235b450982eb08621cd2279c58d09e5211e36694010e821e5482881a10f7a168c64d8157020e483c9a38847064e36646928021212e40dc61090791979366690781070d9a50040d085a30036005c0a8817f090e144c23d85610dfa062c40b93b500a60932423c6cd0f7a326c0ab810716fa308442380f0993712040d087bd1935364681b8587263e487c39984330bcd35e60a890370b0e129402a921f09c60b5c92a4d47a58a16ca694c151022a013481b94709a4b144c733933a9a471ef41a58d2300430084a0d4d238d9a50043d985a3053e1e5467e826326560da43b682d529c6091a67ec1a119cb121c0f74cc995022a4c5448a9127221c7c297832f11d932f60ad894517264cec8218b949973178c2ec876c99372cfc5ab8b9d15064c145c84c21967e2e7496b8b90921b407c811825725d911c6664819e85f706ac5464253840e1b7415341f383562a34063c003018d06561b4830b0541031e06385a30f720654846825317aa2f5c5ec846f1e6e4eb40f9890c832b32f4063945d04a6031c1cd8345211a2f5c0ca8265042a0beca33910f121a1c847f087050d62441c93b8d0909663edc7ea8f790c9646b217dc2530e46031c1cd8345211a2f5c2d187b90da618cc359819504ca08543ca810b05f611c427387591842214c7998029271e11e465a8a1519ca3e347e08f5b0bd207541b4806d0c523dd456a83dd1dd221cc01d90ca9843031c2d187b90f2a161c90f84751e6d11c612980c70f2a05f43b6870d06d2093c61094571eb90bee3828cfd0d62441c93b8d09094a12cc2c3857108e211d47978f2b1e523c8c1f791ac832b0e6c1a28723018e094c085908d0b46326c3dc86b3032a0bec35888531fc10bee31980c7211a094c3ca8f37221e24343908fe105f63c748e68cb89a430dbc8134d098c1e1cda67ec7050e6e172c78e485390a636a469648538e42214a67dcf4b062d0656a15819499cb0d0c1a282bc942b54d450a85e6832b36dc6958cbb188a33e46de83850329336e03994f70145334603f909499930c541b44cbd8216094c0d84cb580525482610cc211a8e334497393ea99371e5401485a30f721edc14e876e84a7000c0d182530302068c0018253193532a60e993fe9937031c85f93971f4e0c4ca504c438b0e137218ac319062900a601480230211305682294190ae12856808802d0211243660a80ed19911ed615e83688e1f0b241638f40862b04dc181c70d05790b161958ff4852f0e0418141f38e4219347f087b51fa905ae81c838e818f2f6c96a82c5021606c45ea82c5018e2e5c5ec837d06d60e4c42c902927f5031e0638439203207cc486810b018e000c2c4870b0872095c2d2920f020e10b414b81311bca0da4828816b19b615c438786a5057a522418a82a8921b2f5406382c503e624345cb8bd916c20dac35e90671769243608584390e160a5c80c8eec8cdb161c06e93be858b2f540f9866d0736068c162483d80fe423a162c32717b2095c734836905560dcc58b94ad107a23e416293fa8cdb068c5ea8b61070e19b22acc3870ab107ce0f992d490a71c7c69147a3838a3de217dcfe121363f720f9c2fb1692031c00181c527f202f406287a303e636723d1c589031649b47bc42fb818e2cc2133c37104ce0b241608852818f031c5ed42918d2232a2147c28d1f1d031e14780c700060e2c129c90d16e506061a38fa6817f094c05f8272818f28541c580030216031c1ca913f1e36215c42c901f205206040d8825707160da41a3830d241d06061c582fb227e000c831838b068e36bc1b792f5285a06046648d2b1a4236449c8842d1a4a487c691418186de4bd4a16829103021a140b542fb800634a46dc8db706d64edc3908859205235e444b879d0b0e15f43428d99282a4fa4827836702d6310a148c36b06fa1e8481d854b258233e20c0cd9b19ca511444b416b81c61c2c2d2842d0ae2117409a84c90fdd031e50a838b0006042c1ca885710b2407c814913f1e3632f40b5834707160df40c081b1018e34ac951920f02ea34920b5c37d000605ac6648d090f46328c1288cfc82d70e2c89f901f02160bec7ee816b052233ec3488c9a82d705ac0d842fba1360bec7f0946f1fbe1c8435e8cfa82d705ac6d78691196a326a6d7ccfb0d7a521ca258fde997b0e5442c902910ae407c1be8db91b6e51246bc92a31b5d1546348903a818f) (ReplayFast.packedGroup 6 0x3d547a58c1d100230a40c8815b0a36145c31d856d19f6084260ed1ad05623e2c7ce8a9f18393d5661085a90a920a8c1b183671aae44ac0c587050abe1454400828b0b5215247aa512b830e4114a394f559af23e2454f912b1f7117762d485490bba3d5405bd185016d3d5603e820f2602172c1588735289902de05b8cb51f3a3d546bc8f89153e45ac7dc40b78562349408480b7235b39641b451859af23662890c65f2129443e300860505d143de1cc90eb8b52436e01a87c2a1a71d1c3a98d66a19743dc184509b86fa153a842cb930a462e5283cc37d045941b65e3852317a1418e2bc8d938aea2f1a61ed07b0f3d30d602d8d92986330d4294852f186130d661a852318794126636898518012abe2c7939b20c20e1c1c18c0895572abc5589331155520ae7cd882aa05b163c9cd501985ea1dec63f4f9b85660d9415a94f29f33526417582e9037651ca7c5d3291eb70e241c08b8c9e9f06ec0de82489ccf06ec7334f419e3e0bba0c8c5912166064279ec53315213cee15991da84ef164413b81909e6742841534f2f8e660ba2795c73121d53c6e2bc857715e13b6e8e984dd05ca136a00cc019002e0422513d1e11521287e51385330a5e287a513ca270a5a290a733c1bd0485232e30483c88eb71d6ca6c46bf91961afa052c079009a02921dac3b5032536e62c88277032536c61bd93f69b233644294852f177d36be3ca90e29b5316342d74d9d833204f26cccb2b0a662cca6c9c05500b24f526c8cbcf0a462f126bccd791f063e2c1148ed29af335e4771821f1db535e6110821d1f3d357e2f38f591429357638f90d09a8f142c23b4d2984ae4f347ac8c969a4b01ec03e88b2985f15e42bb8c2e9a470db41b789d099fb15e4a5f4ced819a41446648279264533962bc85771abd3326828944706d132f644185b0997340e41ca4c9b8bae172c39a4c21837607046104c29963614bc589422d86de08b4a5f4c2786c61c12610c5e50ba65322601d39106de412257fc59106f647ba54fcfc71dc20fdc7dc45dd8bba504499549b386ee0c024c2c385265123564ca898525ae2692423cc29153e309c9828c028d170dfc94a44e58af215dc2ba8d92895f035c0d84035806a1ef414fc5a9091e06c20b2c18b0066157c09e4115972614bc5cd40f1969a14a45a340358d9a168c3ca85a92802414401a811502ca03c40aa85870e16411427291c91a4a50a414f8487079a23dc26e82d58ad611ea14fc4870a8d03c601a811502ca0b543de84af19fa168c84c829f257e168c366848128021e54828934723923494a1483d10b52150c0109099053e1d040d080f1030a121c40085b3113a222c65e92b9199103c6a1485a30d9a4d1c24087410dc61c141b182b3056a448464b95290c2a538c24380f116522e3c5be8a8316ae023c4d940f18b52150c078868b10031e4c5e7852717551a2e7708f891e7a3eac7dc8fcd1f8e08741f8868a8e0b0bac3828816895f00d408a816505aa168c36694010f2a41442d48199095e33b4a419342895f50a42578cb928c513960cc946305664a9a16ac5a321320a7c0d087bd0696074437e8ce5048d059608a80350f2a414436694010b460ac43ad876110020da4a35810302ca139416a8817942651d2272c5a31afa1e54828803505621b34a00875b0ec20da4a358165022a200408187410f7a0c9c16a870b01e22e745cd8b95172614a46a392d081e30e5442d885f0fba220c07885770b6616c42c68bbf0a5e2f3a16ac14b030e50720b2c155206e161c13c904505da1ccc2f34141910616ca08ac0350d9a50040a881dd0cda0374140836305da46c414440f197662eec5dc92d1176100d63ca90510d9a50043de85a3006a041c907934701e234944009429022a168c3668107268e483ca008795133a4ed415288d51aba0d8c38282ea822b483c8c28d5d133a50fc15a870520da235417640f18b461b3401a8107268e483c0ab884728021d040d087bd0f2a006c00b8151022a05fc6cc87590a260c9c8c2847b1aba0a942b08363031642143998cc9072a0b5442b8859108240a407884e517150456158875b0626308201ac8470f2a41443669401006a0ac41b4811510020594240814090031b34a0085a3268e36720b2c0fd2822177c2e6946328ca12ba0a0c79505620da43ad905103420c4c8e4941121fa177c2e690370282083439a814b05d9045615886cd28021d6c6be81a118420c9c18991c901ce051408a816515222a1c5498a7d151647842be83790b1a153a08ac14510022bfc81b40358902211c0d08035022a2a441978a80822b0b541978b8b167a2e049828b54806b168c14f86cd28021e5482881a1022a4d1c8e480351a4a1ecc01090971a46098c67e932b06d21db4a718639090e11ec2b0818b05b2092c64d40358b4647243669347053e50043ca90510342006400d8017006a05440bf84e70ebe1d64289850908f6158421984870df61bf40c582630bce205c02a805306d2184c16b8f831f3a3b6c95290db1f35045642386cd28021d040d080e7022a43f481b8801199133b6a3182b319d920061ca885910ba40a43fb82d509ca36c408744e58af236ba16acbb9169a4f9c5f14141a0a20b5416f8369031650440cc855f0bbe139208ac5a3053e211c36694010e821e5482881a1003e0454694875f0eb236440a08cc882cb)) (q (ReplayFast.packedGroup 6 0x1f7c4514fcf866a2bda7e3c14110bd3d3e1978af795ee4a32792c38925453b861b592b09a53163429485ae91134b1c395888899db0e1c8164cb1a926158c8d84c8d8df64e1a183c067060d310601d9354853303fc14c4c1d87124e7a608cf5925252cb62cb9326900f01c44034b2b8af24242580c08125fd2b96a39949905d92af61c18cca956f123c05a4aaf8c02533a555c58f1f9e16ba54bc50715c526f61be837906ee33524c2cb2d0a5a2caa4c1cb1b0a522c52415c5332335205e1ba879e8fa3163c2c88c008d931b24511852314411b26293852d147917762c785910b1a310205ac6f501690f26076898484c3163c2c88aa8816f03b4a4640b58b52476c13091bd0dfa02dc1e48f4f279e09349ed824b03ae120424385490a8e40dc2c384a502aa167405a8f41268e11ec47290c5143d0f268ed85a904c246f437e80b7006a120424386fb0a92151c81b8587094a05542ce8f41268e1ccc39883c908da325ca6d83e30d923c921e4c5210b66227480f85a90a8e167465f8cb106c60d94158908f054a13fc10593391af21d046468aaf1556260c07693bb18d9098637a80b70bba421c4de86fd0df6121c24091db006a20ac63e82d504c2055455b903684c300d405b91db0bba120424386fb0dfa26f437a908710564f3c1e484e504c230d42d9889d0fa2061490e92b9152e2aaa3e8cc7d279e062c40b82b129b61f44a658cec902f2b9440b47d185d60ac43b587d090574f3c232845f247635e46cc8c8d157a062406680dd030a20ac5808ab729b615b4a5c482b830a06241d4882b18220f94a4c4bf98b3a145a574d1c328a92b96364932a85ab159416a4ae381020fa21dac3b50b612af695c8c1c943f18f42f345dd8dea17744de80b7057e161c0aa9037090e120437e8cb1156e15942b584a5143e11ec85d8639100234a255bc4df09ba1ccc02a83cc943f15942b584a507d211ea2eec6f50bb91a0e1c490768bbb26f42ee84870df61bf4130c0351562476c6148a1f016e36442ce8481268e164427285b1113a227c81493c70ad64c6423d83e304c230441b18bf9054a4f6c107918484c3364455893c7095615b42af8a1f0d06062c12693db05b244ac2f3826106d12ac65f28533175d1a0e8118a1f0b2236446cc8d791e42463491d82b109624ccc5f3912b03160bac382855f0e2614643cf815b069e064a2eec9bd090e12041e486fd0df6476c05b80350b66227c61090291562092c12693db03ae17743418abd1df22b945748ab715c61c7c96c4683a572039401680b30d064cac2f3863b0fa330d43e88ee08bbb30841d4846508be18f45fc8c1125721772608c18918212ac62d9889d09ca30d41e48ab115564ae46ab8cb106c60a941058cec95630ac46ab92b9152f2ac42588a96983b2aac60e8ab097f30d8c15a8bf89f77428428a49bda3b626f27d6d0fd1f5a0fdc1fe8fa89f730dbc85b4fad9f5a0fc47dd4fab8a5a149c5df4f2da2820f62770cfc71f563b847968fb900c2451261acfc71dc208a47ce43cb986a0f2a64bc5e704b6325a8d8c2df29a53be67fc8ef39de63be477f50fd9dc63b741f78ede9e833d0427150f78ad6158426f4cbd997a243a824d3990b613f3e955889c9f9716bc83e84f49f17163c9644f898b521f0a79ed08b0f5242ea6afc58f06fa0db485b4d299f3a3b847c487d1103a3f3a692c58f06fa42da676c2a71f963b847d58fc71e5a3e241fe828d0442317a5f7c5b315ef111c1ca49bd8b5246f2236c1bb236102de37a80b6832f0df483b40b781ce02dc87b91db15ee1204243846d0df61bf42348d25020a4f3482788d90b0e055412b93cf006a16a482f932b19da0d94a8485210a8e16cc44e9023203e3c840cb94330c764ce40ad8c8d0322260e5fe8bef266230020cbd05f006a081c6948983137a16440cb4ced81ba41146764d2595ee43dc37e93cf08d21bec2368487090202dc8ed80352a1e01f46bc8c8d2a1e039c6928d5f0a4216cc44e902320922abc4e58bfd0e8e2fba557caaf2091357e692807d00f6009c94c876b0c7e055458087330e62536ca358d5e96034a1478f84e095ef476c87b80b7006a120424386fd08c63cf40738587206e2c0405e90fd00a20d9490f88010ff62bda646c5790aee323279ed47f206d2c0615892d308612bde79e8579154e2bdc56d94f116013cf67c58f3ca3c306ec0df8280a1d70e246364f3d953a2a949988aa8950b3cf45424f3b89523cea795c2b51e5517765438a951526163c4528a7a816f476c24390eb073217742d4854908da1bec37e8469016e041407f8257279a413ca0b932b0e6a06140c48f9905d60d9482240b7aa1e01f412580b6a3b7068c87550058b1e16c27ffc3ad0bc617643b4851e9ff33fe47ff83f1200946c60df8282a35b3fe47798ef987de3be27fcc3f707fa3fe28b5cf9d1dc2088c7b650ad8af215d45244f5586de548a0b2d47329320592575c5770aea2baa60ed213152d2a7e1c493288bbb43dc243803509021bec37e85dd08d211b42d487c309ca092c12681d90792152407381a31e964cac3418735153e2004614819102b6146c9a1863b1abd2a7e12681d721fa3eac7e68f9d1e263f247e38a9f087e1e046bd45dd88d21bf4236848121ee121c01a85a90bba1f0a1e4cf1f079242b430682ee8bbb13942d4854901ce068c2ee810501fe) (q (ReplayFast.packedGroup 6 0x27fe3ca89ff141229c43be8e5111ba3912504c5690ada1d4c3a38a0914a927fe1b2831f0ad21e542b689ff1413145446e8e5094070bd45048a030e8a45328b3d0e707e208543cb87950ece1da427382f1229a252433392c51ca145368b390e4a1cf08543cb87951c8218a48738e8b0ece1da4273850905e210348ac914d26c5439e720821521ce209443b916f1d023a348c0c6fd11b9446607b8dd0a1bf1e643cb83a928a1401e1fb806723493b2686f91609c9f18443cb8d069c9318bc1254e2b8ee607c473c84d11935387e73888dd1cf937e61fb80652349353e3ca938703e1353645e87eb1161352e30e85ed1192195c73886e526b239d26a4c0370bd64d321dbc43f076d341e268873499ab11a46fc4cd39c82390c9bc8e48999f01948204bf188ce377a458c3fd225d07d603283a90f321e5c3ca81bb25a2179c2f4860f11622fc40fa87710a0a333a0face2b1d7a1e040fa4ccf8f2e15a43ca856d0ed214625f8c8b10f2e1e547578e831d5a1dc401e80950a0a1fa474e908122b922c63cb879511623abc741877107f6141474e48b18f2e1e541ff83fd1d163a0428287708e370fdc1fe8e7e880b17ac372865487bb3a741fb8dd881330d9418e80f7042a15a42b6824b080a1c6c30a865f0c5618bc28f80991bc639ec7278e2b1d322fc475288dd1d8102667648365063a394c72b836705461e5404c8e171c960bdc27888b11a9e1af46a440998132209443b83dd1c3122c66698ccf0e8a3352411ce8d07e2379238dc1bb06ca0c7407b824b0c0a10143cc879725a2179c12588230ad215b41d4851f06ca0c74458871b1a0e352c6f18e9907e23a2a6a5c79513fe0bd417f8e1a9a0f373c72183f11c8122c61d48365063a08541f586671162237472885690ada0ea428f87951d820bd44ffca0913fe1d1450148dd8f2a4e1a458ce3f1c3639b44588e7a90470ea41b2831d042a23746e98e3f1c3639c473688231cd523762b4856d0752147c46e8e171c86391472784e905ee27fa46ec3a9081a15a42b6851f11ba38ac71091811c3d23761d4879505e628244ff8a030e8a378c74c8e8b1d4a208e01e93668e3715a42b683a90a3e0d9418e879513f2288c51687531cf6393c1798e2a881b10346ec8e8f07e23a02206c40d1baa0fd473f440d87da0fec6eb44058f2e1e54a7c40f7842a08c411d80f7081a401c202871b104618e496888959cb20fe472a48238e364b4c72b48079ce20fcc736471b87d6449438d924f224a1c6c26992b106ca0c743ca876b09ce38f47298e03222e386238dce5707de3952202d007081a03dc1f5823b046208542b4856d080a4ac428f8d4b0e36201c4118e568a8312cc2a0482387d60fbc70e8e411cd6461c17984f10ef616f441191170a822254703875709aa1c0474448079d320fbc745471b8ad215b428f924f083212cc269871b1cf6393c7158e1122323af238dc36505d64ac418e871b1c7e386c7368e051cf204ac3b988068e374ac438d8e171c8637fc72682f709e20b2c683471b8ef60bd438d8e291bf6387c2f682cb0e0223748ac471b8ef6461c41188950e3613c474b91191c111c6e17a91171a9a341c3ab871b1c1d352e2b4856d0a3e0d9418e92d31d1e39b47218e1f1d324b9c17984ed1a954bfe73e877b1d814b9e3bc87851cf54b5624b90fb0dfd401e026900701ed4b4e1f98e58a42b48541f783f31d01485674783f91cfd401e1f591c29a8323641424479a6ae3aca206c23f1cb5101607b807907d64d9207bc23f1cb64b5411d8231042a03da172ce6d00e238fa0f8c77b0ef239c207bc8ab06ca38f4729861d230e386480388b72102485418f8e6505ea02648ac81f100d6395c6fa82e5081a141c07b42e59ca639943bd804d0f2a39641728e550c22101423c83cd1a8a398435e84811a810b96000804d21ba202489d8e030966398c1729102a42b22ac72991871c32433c7f98e57081623da803d1871c321e549698e65242a396489285091cae401c3b552d5847608c411f821510ca22d472d8e3d1ca618748ec8e630c1e4b4c73292151cb2106472a90830bde12cc1dc84d5008a380a90ac61d242a1e1472a850326ae397a969c61d0ef6196428185ef1cbe4d5c72a52d18f321e5c0dd83a70c22179a962c5c10f7d4ac630d861d1c853a4e9ab8e92a5573a4474183f11bb54a9e2f785ed1d112bc63478b2a95db2bc457e869915d92bc6349869115e10b663158637048d04ce16c813287bb01bc27883dca52b111c9b648ed86fa15e447652938d7a41da909c0ed24254a161bd8591216d49de1ba8691165549563ca94b0a42716442bc91eea3e70cbc9b64b41885a2d028edc03d0bea0ee2894c41f26dd3c0601e82290c3644a48c84ef79dee3c0477e51c380ea48ba803c2f122b13b46a72821d042e3b427fec48f01513c067fe83fb200d3bde77b8f0107e2400277bc3ed07ea3bda8d8c2f111564562872c62921c9468e31087caa337433c1ee4f43a02612f47a14cbd8b1e32f496451418b2216c47e993baa2572f0c5ea852d175141262c79048a05f15fc29d902ea1fb4d043538799234523b61b793af205a227c45490290fc612fea5f8777072110ee47694be856b14bc38f857d0f1e128c2c692df113a227c4439029097e1e7c3cd83550876156a0a4c2b529120522862c36f0d224ad46b550918dce) (ReplayFast.packedGroup 6 0x4f401980cb01e902b607783f907fa0fac307860b0bde0e7c23480ad00be020404180791b96373c6ec8ddd1bc2371c30e84671bbe19d4146812903b2378a094c1b50e020bfc2e4882703ed02b62b180ad00ae301a056c5cb07d2119c234860f0c1617bc1d783a9012a0d9c2b781bb0b7237646ee8de11bbe2a5c28286e50c2e372c6f18701015a04a405d8165050a0782094c5cb152e183c1d481bb0252122c2b1856d030a138c2a441298b7a12841b2856d030a033c8f840ad9b8e01a433a83a9091e120c0928dc7073e0d9c2b78dc50176010421f80ad006628cc09492cc8b73025405340ef812a03dc0778ddb07d6447a07bc1bb0c0a437a077c3fb075e0fac04a8e9d01ee03bc2dc8e2303b23abc8c68e4705fe0d9c23384691d560aa46fb828d16a916e60ec809506ce0d941928417887a48ea077c1d91d5e342475687010bf20e7c1d78095010200342838ca522f618542348e471d5637dc0da8065051a105c17881f7103e208447a87f10cea3aa49ba8df1021a03ba20bc5630ada16e4271924881ef021c1f5809506ce0d9473980f7082e020400685071d5e45ec31e8b0108d23aac72382a91bee087417a828d18b903de739809506ca388c04b8e47063a08745934097a31a4d2485d409586ce0d9407b8097046608bc50183eb012a18f485d92d1200e40746ed83fb0ee23a7280ec3eb217618f41b3836507fa0fe43b88dd8a00f0fac85d863d06ce0d946ea8e8307fe3a043b8c43d152e14149bf40959406025404b823301ee375c74883ff07fa3a3c3b88e7e9407025472b8a032232025c1178233042a06ec31e88790c16183c8038e5b203a3532031c063116135367298e631c321e040318d4d0b85401e72d9007203b2dfc72f5007807a393e7298e630f0200342e18e5922e622da5bfc6e508ce398250fc4671d6d280e72a8095012e06ec3088e5710f31e643cb83a9143d025607b80951ba1001e343800711e91dc604b822f06ca104443c924e812b0f4c04b822f046603dc1b28771012a0fac1fa92ab249e3a7443cc4d109a60bac8694095812e08cc3b8822f1ce6019c50192d10c763abc72788790fda025401b8df124ca3a743dd84b316fd393e50192d10c2a45c2501c09704661dc40338e83007a280c04ac2150129280e03387e7219e280c8bc8eae9407019c6a284e707ad1dc604b82150c360fdc3b8861125a218ec501900723b2140c3c2877b1d4a393c75e45038a06170c780c6e30f324e0472f4e1f80ce450a501c097045e394a3b8c097045e394c70f8e550ee20fdc0338f010dc6280c75f477180ce08543cb860f11621fa484087350966136218dc7970f2a18ec18d87709c3f0fdc30d8067012e08bc10a8e1f26fa39aa70fc215012e08bc1fb861b00ce0c1c8a18e1e9a8b1e5c3ca8d449c3f186c8c891d90dc6387a6a2c63b0ecd025e04b8e3c941316f42a1482580ae49420ecc7970f2a02620ebc3ef23ad025e07b80971ba1026631c85050ecd025e504809701320fdc03290d48133025c45588b5104a1fac40f90811412026410a81d703b2342472a8e5922ba398a532ce890efe3a0226cc5ef07fa45820ecc1d909b2356a0ecc4d90c3a29940ec84011cad29969bc93771d2e3a3c1f5938283b318441b385630ada493c46c84df050a35120ebca09013208f410a81bb1a12075c1d3805b0c22356c869841126b20d145328f1e83af02646848097103e420450481d7080e395a0ebd2a71caa0ff48b084b30b7a152204bca09013208f410a809707d60ffc1fe83f71cb2342488581d703b20d1472a8d5b1e3e0e9c0dd935914cb18740da87990ade15a42b18e571cc6397c6dd84671cca398496a87010ee61b94202867514ca4072885d0d31ca9439e73f8e8788ce3a1a869d10b1a67016c1b38d329ab717ac2f68eb326f23a5a04bc2150132282404b87cd8c3a01948d982f1036a1e5472a85ef1a12398c3e6865925c61dfc7328e592712356c72b47cd8bde00f41cf88b7117a42043f5937b22c2475c04984b31c06015c16f815902521f3406081851bd534263cb8d08812f282404c82150f3215bc3cb85690ac606ec1d38611012e434c6dd8e6525c6342473150d3812e18740328e571ab6398c89c84d89ab71e542f688c90cae396437193871cd11366308879705c21cf426c84d11c06480472c4097917a1fac45a8d5b012e37aa6adc6112496477472b4d598fce433c87284e70ed534261708d089a8b0b7c8854d3f873243ea699d26526b20a125bfc45124ad282604c823d1cb521c63088871249637c2438c367017a4de4142409981ee026412547c180ca21c4706441787d623dc95543f18966440a0d4c7970f2a1d9c3b484e705e2453204cd1191ca6026407b856906ca15b40dd860521be0fc432f862d0cc20c7c20b81a90a2a23741cd87c083531e540d4839b14122dfc6a28d3f1a171d147604b7f8f2a0cbc6ad90d31d8128263ca8d431b1e360c3a98ec08f8328245d541a98f2a1efc3e081a902f928265bf832f171d27fe9888d331a160cac6ac44178376181486f89ff249e395c1fa841714071e54962441780b60d9c1b28ea7082e13449af924705d60a1488549ff881a23744fcc8231d350fc60dd860521be4464729809901ee1e643cb92d10bce395c87383f122ce39941b2831f042a1e5450189ff0cce28b4514874713f1)))) (q (q (ReplayFast.packedGroup 6 0x39540eb9081116e150420f85448cb70f9c1ee80990f2e1e5446e81a90ee2186c43387670ed2139c2848311104a39046ff8e1723ae01bc32d486787ce237431d8e5107ce02641ee88dd03521dc4412c3e71a1223740388099235e1dee439908110e11dc67418e0d23ae219486787710c763fcc72347718f2e1e543b3876909ce0c448728e4683530f7404c80950fe20b7c93685cb0c160d2418887710352396a3b8c41f0e5b0ebc05441a99bca394411081a88a8327e432b43e7800e0f4c04c80950f2e15a43ca856d1d023a946848ea307ce382c3f885cb0ece43b43b443e787a61e5c2b687950ad2429c722886723ad0ece6448c810e5631c2055c04d05be48840ac400787ba0f4c3b886e30ef60ecc0038e9d01561092003c3b30ef61dc4371862507ba0e8404c80951a12107c1f385411bb637842f787730ca622dc45a9081219e075c4578dc91b961fc441284b3000d15063b8877b07660f9c684862507ba026404a85410fe217a43058e5b164e22dc45a9081219e458445784b3104a38946a481851bd115063b8877b07660f9c684849b0c4a0f7404c85630ada138c2a08ead1c1a475c43290cf26c6139c2a1454180ce342431280990bde469459343e7883e342424d86e30c4a0f7404c8e8307ce37549538653116a433c9b184e70a8212cc2a14541813234241ee8e83254e189437183e70ca622d486788af1c3a107c6ea936309ce22ac45b88691d121c0424d85630ada1cbc15f854109c6150a2a0c0950fe2172c92d83491c820bc4110915887671dec3b886e30c4a0f7404c80950ac615b472c8d0907663a0c1f392a70ca622d486788af1c3a280c6ea93630e5a138c3f885cb24b639041108c8687673424371862507ba026404a8541140622e42f783b3096620946468de1164e22d48678a32964f1b8c04c8b270ca528ce3128a32991b12cc2f786e30c4a1dcc25e8653116a433c6e48a33a6c61cb62739248876722e41ee86e30a8202545018d090c4a0e8404c85630ada001c3f884e31745001e2f78099012a172c305925b000e37847598e4d22c241a49b540078bde1c043b98653116e420443484d907720ecc39680071bb922e61ee86e30a8202545018d090c4a0e8404c85630ada3ab46ed85f90e0222e44328c8d1746138c3f885cb0c16496c7548e47036a1f2c33a8a331d55323625984bd104a383245cc5f90132475c8b08e0d096620922a0c74107a615a42b6851f0a82455475845418ad202643a0856d07a6147c31280950bde22e432988b7116a420486788af191a16f42a084d89173455445c4c8da46e372a593c7731cc51dee3bd8e5894671bd4758477b8d3639543b883dd191a17bc37186250132394c3bd8a330ca622d486788af164e3c82646c6e30c4a026404a9191116a433c4578c8d1c36280c1ec8dd2991b18943718099232222d486788af0bde28cc5938c8d1ba12c9e04a8a03164d323631286e31e5a464262ec795073217043e24c078ee623746848ea2964f1c6c70b4b01863e08748664a3380e24102055c04d1d0217bc31280990ac615b405584db1d461dcc32988b7116a420486781d7115e382c9288e209407013420f912693f337941108e5091731d042688d0925fd1dc63b88e6890e33afc74681d71c251fc602b92448ee3237472c471b809a107c911469b87ba396a32ac7411a9e4bfa268ceb10ee63afa1eec3dd083a1814268840d01df15b42b184db0ad20f4c3a085151caa39640778e6289a339541ee841d0ada158c302840d09b602543cc87970ad21e540dd8e650c5a1da43b385e70cd64d0c37e83131cb2398c25a8a450f063e9a206c0950f2e4964a84873487bb025433886fd1cd10ebe1b383ae81df12d43ba84e91b3d02661f5809901de0f742688f1f081a19548c088228cab03bc1f584d11e3e02641ee840d23023a6a324c62b24d113461ee83eb012a19c4268924707ba02541f5867101de026437e89f889a302542b7856309a2474c37c845c89a30d9c351828487bb134407780992556376c74883f5015a0f72323c71b1bae0fbc6ea44d1813203bc2688dd707e60fbc6ec80ad1ba9134604c83fd07ee0ffc73f80ad1d1d0ebe091828481df0fac04a9236815b025469991d2814b15a4785409987d602640568095223d026605280f701323a0c07b809510e2474a04cc0a507d60ffc0778099075e088472a81bb0c2221e471e4099812a02648e992d109a21dec3b98e2b1a1234cc75144d18ad20ea40dd85630f3215bc3088dbb012a474c6998ea481331e5c3ca8e8107ce026474543e78ef61dcc7358d091d110ebe1d483d3012a1e642b785690ac606ec72a91d30c2220349688f1f249e099443c8dbb057e185431a843909660ebc1f38ea11d72134475b87010e5e21a445b86550dc63aec23f91fe87cf4b4430a861107ce19542028f0087cf3c7c21c809523a6099445b88b5117e22ac90183e70b9319d4372869a87cf4de466a43af99a6392c33a86e511721012077c0a507520f4c1f587990ade15a42b18795037617a432485eb0c8e21e46dd8cd301de07967408e85191a3a32077c09506ca20349278d5b05c2134418f8e711d4a0bd463f40ad814a37541f5809523a618441b393791a8102961d487990f2e06ec05685e707ce02b407783fd07d637440dd83a9012a0d9c1b2856d009a02940f29127232a) (ReplayFast.packedGroup 6 0x22d475090811156101c0ec91db26f646cc6448c8b1d721c7c3438750812f463417883111d7218643b987010ca6472c45a8ea111be101c3ab84e721750036031806f0bd603bc23384070c82026404a83651cee08a4091800d012e0c747138e4b18f60bdc0fa41238c7a18e47258ccf1d7103be1d4806300de02643cc8797037603bc30a85e70c1e048a0b8c77f0f0a39e2091c641010e3c8401e8b7f1c9e3532077c641010e3c8403785eb013203bc84088b716fe195a077c3a90f321e5c0dd8e611cb218d48ae85e70c1e398a031c06f0bd6190404c80950cea1b9430b817103ae03bc72a8dd11ca63c841cf803d03ca195c84088bd0fd6018c70c82df1cb2472c43193530246398a16fc795080e141c64589ad11ee320c47a874b1cc9048e04a81bb0c1e496409141e58c2e1b9433a85eb0132025445b88c50cae4dac11482df1c7d03be0eb817100de1b940f288b5115603ba16fd183247503be04c8dd101de38f411087cc83cb01bc04c8dd101de4dac71e41d78002395a0b8c0011cae05a60268079081616e2091c8791bfd01be0008e5701ee396c233809506ce01bc20b80951c7a08846e8840b223d01be72a806f0bde0ea404c87990ade15a42b181bb1cc2397c30b860b0cb246446dd86e31cca1954734935d180d01be04c8095116e420472f93751bd601049bd843900de1bec73440ef812a02ae1b3841680df1e64a9b4007870e15e4816400580820eda000c0010a420f9c34d861b000a000429083dd07a6026404a87970ac61e542b681bb09b64a9c0038a651d12196445a88bb219e212c44c8e1d00de12e470380ef084a37541d9916f26c60afc16f8e8b09ce39ac32d833d0b9644b2037c5210ada158c26d8099012a3204212804d00dd001e00085210ada158c26d869b0c3600141ee83d30132025418380ab02d23204212804d000e05c4464877f116e22d486e9081219e44ec44c80411bf6379c09191e282e3186c3ca8e0f10c646ec43286e3219e3afc3df8899093a478c7144169896a12dc6f080071c1d02ae34d800500020c1c30d8099015612d473c8de10f0a03bc4248e29116a433c44c40ab8d360004290856d0ac6136c00283dd07a6026404a8c81084a03bc30d852107a615a42b68517191e13ac70d878510124512002c0010a420f741e98095000a10940b48e831bb602ac92c950910363832055c17107ba05a47418005000214841e984250132158c2b684db01563ab20b8c3dd02d23a0c000852107a6001421280990ac615b41f384db1d5a4c2c3c184b50eea34647398eaf05be1dc20b4c005000214841e987970ad21e542b681690efe1de41f38de11d7a08848538e4c82d339541ee80010a42001404a87971e4205a4307925905c2542439e4169800214842b6856309b60f7400283d3084a026473180ab896a35fa002c001000a183c290840c801713a400587ba800b000429083dd0ac615b426d80051d063ab405580ef1c4502ae25a852107a615a42b6815b09d6145c5df4005800a398a003c0950fe20b7c055860b075e49b2002c0010a4215b42b184db07a615a43bf800502d2056c2758517000e000404c861b0efe05c472084b5241906a671e8171843e394a0b4ce1901df013404a806f824e478a003cdb51b3e1cac25a84b91a4e0b7c7034005800214842b6856309b600140778e64800b186c0008099012a428400288991c31001604a863b28160bc42b683d30ad2000429090a10a2e1d043bf80990f2a21cc43a908110061ffc0b4806f1caa12d489d8005000d05a604a90a11c31001e2758da30a6a36840b485792281000672c869b000206a404c8007083e05c40eb8de51cfa186c8ec88b5219e0b9474641d782e2001c20f81a907ba54020b8c007083e000434d81a907ba02642dd85ed0f2a1efc3718f210c36195c45a90cf1caa0b946e840078d36001c04c879502e216ec0eb8d871b1e363430d85790b1e16ac44e889f203e40a43d587a7069e0e1c3d086e50cea230c28e41d780021a6c0d487811ca505c634d81a907ba39f40b8821f2a02075c72841718d3600040d48e7d0f023a342de85ed0c361c4c0038099012a1e541b286591912322c64288b7116a15e4676902d2102433c62f8383071221c41728c7b17e6015c6f2812702e2028a022d07d0b59000634d8795000217bc2f581e48003011445b88b5117a42043f585450002398a172c61b07b100068678007013202540dd860f24b20b940008e8b1c0e196c20f8dd500ce46aa32dd0cf0f321e5c4d785e70c763fcc72040018c1e02643cb873509660ee400091ae808b01142a2cea307cf183c20640458c3606a404c80950f2e398c307925905ca195c37188dd0e6a12cc7468e7d1c2601141dc886510de22ac3f683e71bca280c71688a70e3639421f3c06711610b9604a92590c1e186c0d4800701321e5c1f38e7b1cd63814022873509660ee443290cf05ca47f46a28e1b09ce01bc1ed42e58c360f4c04c80950f2a0d941728e3f07b608842738dd30ed6280c18e43e78452087c71e860f01321e643cb81bb03ae378c31d87351a8a179c29e894883af025438d41a99a12398c1f380070352075c76041a987ce0f7432d8e5b0a8206a471e45418f2e1e5431d83110ed106a637181a903af16ec69f41a983d63424953861b0132158c2b681a909c61dec87284e71c06)) (q (ReplayFast.packedGroup 6 0x264c4c4919f0a660cd439087410875193e2ae93130752009c1d5802d0c9d195622383908ca700d4974464f8d9a11ec2479395021118d629789568c4b123c1d48027075600b42d186cd08f6121c9d48481141628340fa85770a4218940848991211a164401a85ab142e28644f19289113d18962d186cd2752121c50581f50a4212045068577272a00d450b8a1913c618660a088968c2315e42bb8a388c1f035c82745f98f2a53a22f6c79511c116e62a481f4881b0eac1d386a30819151636782a48a8340e49a2451da68a40e496c40d98b1203640c5450381ae411a25dc37d097513c61d383ad188512f619f839a89770dac48893b6893b1f1c0634297855a0cac3a482968847061c7a2439d93b2283c7e387d285d70ac419f82ea867b0e1c555417ba08a0cf43ca85d90bc6140c259839d0ece150c760817b0e3e29d43a28a5682f71e542f185d90ece3b041d48e9b0062009c52a84f11c5a06940bd439d89ce00041b28503096600c400f83a71d1a12f4709815905d2127425d833d0a4217e41d48e9b0bb2009c1d6851d07d614fc2118a5d14de1c642a0851f1d8218942a2839d10e643949b18e511bca08d4108439d874e3a340008e3b008e06cc2ef85d1073a420440a88f52482073c344843904ca1abc75a45458c4a0bc418787571ca2239c43b90e48a831e54538858f14de17642f18769067e285c1b7909a884714fc0008365096600c400f83a71d1a12f4709815905d212ec29087950bb2178c38f8a6114ea108c3a08769067e2864268c37d2059108e3ca8a7500020d941748e3b07520eb428f8ec10e8e1344503808908460d047288de5043226e228ec4b914561c7c5144503867a0e9c74685f900020d94281849d13d20ba428e854107d612e22a0c4e7074e3a340008e3b008e0ea474d85d9075a002c432886f219e1f640e6821521ca39442a0925b0a3d14765228795149617642f18a3d0ece342a281c3a7075a138c0aa85030a3a14f425c89e48a3b1e544fa89f10bb2178c3b38d0b13d9140e0008e3b074e3a342fc83a91d361e542ec8031004e178c1648e7d0a060fac29e800b0ece219476090cf115e38b40bf830f1fe63942281c4b914561c8451444b987523a6c1d38027003e48bc411449d800238ec018801f057e0b340ac8e12867b0e9c74683ad09b60cf4753441787560eb475f8570881b1624071845c87bb15e41ee8a210803227c1f3d029258d0f7651186c91b5108fe11f81e68133160c04c43d994764b5c4ea43d3890a07d44a443b5876a28d434c89cc876b1a3c34889c285bf3ef47b5826b1e2107d60fa8127003e0fac01380a303e905060a0890283eb0e9c1d481f505be0fac2ec85d10cd20e9c1d481f505be1bf477b42df9ff20fd41ff83fb1ff507d616f83d30dfa07d41da43d3874e0ea477b43b78b3e15c20fac3a9074e07d41f683f31de90ed61d483a71de50ece2d183af8b12411216fc5d10bb20fac16f83a7075246b43348efe85bf17442ec83eb07520b7c1f683f90cd23bea19ec4b512ad0b7e1d38edc843f0ea41d6920a83eb3bc41fc8efa83e316441c083b483cb4a542d941d9804e007c05141d7836e06e43ea4169870a484a091c76302f1043623e894881df11f448c40ad92ae14bc4b940998f2a166c82240958cf219f415240918b961754355406f821a0242031c3750d2215e43d040058bea001202dc44f0c0e1bec35386ad0cfa4f0a01cc679291e1a9a006c00d192a36dc3278d86801b0034649864b1909003632686511b09002e02383b880030254000861123a60d9c077800100de002c01c8095101a0b8492c92d101321054209840100c60004209800b00721e1472d400b8002048c20081d9001a02b401c809500022034037925925a2184402d8099001641ba07bc0031559002e15f84b3166608a410f8dc91bae373c005863b1bc5003604a800123a6075c05680950002203403782e1057e4b4430883a701321e642b785690ac606ec0b4800d01ee21e46dd8ddb1c8e2074757400d9bae3a44209800c82d3025400091d306ce07940b4925683cb02b401c809500022034037925925a20afc04c84b30246104c7068ddb00163abc31d8e47043a1f020ecc0950002474c0ebc41526ae1cb2056c09500de000440682e11ca5018e3ca8e051ce6374c73692e70c7638fc900822100c500e604a800123a6075c04a806f24b202b47058001101a0b8473892d10c2a026478f8415082610046ec8e9d1d1e00e4114806722a5075e1b3816988a230aa037c095000202b403786110fe2158c2b684df00b641ba037c00100de016c308906e80df02b400092d1012a203415f805b013212cc0918415082610040b48dd31ce639c473c8e6d0efe17b4033806f1cf618cc31d8e771c7e08846fc8d4a836b1e040da41698002048c2098e5b0002048c20a84131e424b4420080ad0c2a184404c8dd102d2140c8ec81b582e23a8a0b4ce5700024b4430a80991c3d048e04a80010c22474c1b380efa6ee3502056c0ad0001025e0f892e71d4901be380915711b61cba031c7e723623562000c00103ad003673683650c5a18c474c8b011c85000607b8e5b0002018c8738063001a000472b816917e100360eb806300de026404a800d1a12119c75b80970dc6317475d4097807a0e7c2f58795012e392c0da861d044201949b591cb116e) (q (ReplayFast.packedGroup 6 0x3be0bc896301de0434856843b0346046444f9029090e27045158a292a662882077c1ab034604340bc843b12c642b408c889f205203bc4e989c1138a273c38f817b21a103be0bc8963021a42b408c843b01dd04662d884230b22265a077c89f2052177c2e886a9003e00b408c8923145611f407780e528f628e208cc06306ea29049418a66821b043408c8587208a05e425c817912c618442c585b1113e40a4243859d03b2151c0fa465b8e8a4502086c1190b0e41140bc847d0b3a151c0fa810c8973258c2c584b88c6b15e440b45f58bea3b522fccf811efe1dcc7be45f58432089c7ca44b9926225ac93b897a84470e647b78ee304463e7a20bc39904990bae1d982ea875f19741d782172a150f4e7e992de875b03b49a543a7912e14a43ed41d99382287496b8a2a823f15e454f41198f2a05e40ec811903ea258c1d3847d138228ac08f8a2c874f07642ef85d10d5203bc72f41d9890e120408c81f5145627042ef85d10d5e287434c8e5e82f711f4077411f8b1e49dc51241198ad2158c2ec83d3023210748c0811f248605ea08cc1d90bbe174408c84810d5104660ec83d30ac60ea41d583a708ba046472f871b08720e9c72a83a91cb6395c2fa80010132009c30d8e2f1cc2011c3729233042a089c8948dd083b30f4c20b85df0ba21abc72f811f097217e41d6841f03b10eb60008f21049a0eb22fcc4170132177c2e886af07a6047c1cc86fe89730ea41d3811d093e069c50e89c10d3228aa08fc3670ad21e540bc80990bb217441d486fd083a0e6c08f85470cde1c8c11b8fff054623f220bc5df0ba21abc07788dd1d690f4e2b48099268d0ed63ed87a082f705ec20b41798b7a0f4a04cc17912c6122c04c43af9f06086c7cf43ad936226e434c89a8830f05640c5417981320ecc1d483a70de605e4243848f030e28b20bcc6b302f202643089077070e1b4449942eb890e28b20c8c38320ed061e0ec8fac82f3120404c412586f635aa077c3b514d2274c3498a38813312e40d181ab01de049404c87950b460ebc250841f12c641142c385d10bc61cd430886df097214841d48031004e0eb432d87af0d06147c0bc815b0c6a16cc44f9029030e27844d2892301da06420c3c5f925064b1c0c3834f05d636e44c446838b0e150a32dc795208a161c04c89630a421edc3a0854309ce42f428480270bb242544bd85870c6a17442f18735075216cc45081870fba17e438f87870f1240247a38f971e0a3d8430d821d222d18d631a89968bf324844ef8169134112e609280990f9212e40d881250f2a168c8228587013203bc24485488973049404c80ef0bf24e5c2c3952a88d70de41c943d9a12216ca10fc3891555049607785bd043e049423583d9075e12821ecc21f0bbe176423586e101de1acc23e83d908fa258c29085df0ba216cc35381a3208a196c0c4904e87b3087c4b1846b0bb2177c37080ef0a421acc2d9889d113e407c81489630c22177c2e886a70d9241140c4904f07b20ed42c787ad069e1e8210fc963024a11ac2ef80ef0d6617441b3800109721f1434d821f0c221a9c38c44b992c60ea41d384b923021a0c38dc3eb03b2069a341c9630d06087c250468388fa1a0a34dc3a91d360e9c1f581d9104512e6341847d0972087a341c5df0ba21a9c34d41a78c8e4aaa092c5df0bb211bc23586e101de1acc2418489091a258c29085df0ba2049434181a70b661a9c827865a8d07258c308852112c616cc44f90290d0629ac50d8a3b0c9e29d2341c52112c616cc44e83a9075641dc1c18b2d06fa26444fb87a90a8d108e2d985b10a5e16444d040ef87a6258c0fa86b301de11ac10f86110846068c49586831301108e077846b0e3641142c383d312c61acc0fa85df043e18442e886a7074e1f14364894506de1cb41da900f0846400c25b8a4b0b1e2caa396c3d312c603bc23581f50bbe1764370821f0e3641140c485d10d4e413a38dc3d312c603bc23586b303ea177c10f86110ba21a9c1b380010d361f1438cceb50d920a0c1da46c99432065c53a469b8c22068c1ce865b0b6219f62c78591134d196e44e889f203e40a446a92fd07b229d21cec00106ce0a0a10fc47d075e28945158a2d06ce00042c792771382048e071828081df0e740d581a307a6258c3ca85d1075200c401385e3075a11ac36f9045075e51642c387350d9216442d8889d204618d40778123043d03be1e984a112c607d432d867d01de248c15a891c8cb7177c2e886a707a6258c34d865b14ce294415a8a348d37295c9f589e08cb70f4c4b1816913be196c34d463593b21c6448d439d87a6258c3ca86b30ba2178c1d387c908d61b7c82283af0b0e061c4a287350c6a40047a1839c8c6b18d45338a371aaa29ba38cc16914911b262ef85d10d4e0f4c4b1899f134226544d289970d1e1a6a355c5871e4d1a6e297900c8cfb28a424489208247048c28b465b93ae1a3c4f0464f86de4bd2312c36f0a9d16e62bc836f25090f762bc836f0e7d0ece3ca83b30c221e5447083dd0c9d0e761ce8a4888770fac2dc43dd8f2a16a41ee85a3090e411451485870b710f762d483a907560eb421d85a70bf2161c366847b090e00d40cc854903ea145c51583dd13c910ee21d862507520eac2d186cd08f6039c57f443b8c4a0ea401383ab005a26942d186cd08f6123c24380350212) (ReplayFast.packedGroup 6 0x6f400087990f2e15a43ca83650ada17c4064860d185a179c17386150c76196428a88b7102a07d46388d1f1a36073410080431a0a1d4c70841f5803e19742f885ed00b60c1c05587970f3206f400580c90c1a179c616863b1cb207d410b84e907a9085e73682c71c1107d63128e7a8193007c32e85f10bda016c1838e59001602ac0de81eb00021e643cb85690f2a0d942b682e9019218242f386150c76196428a88b51b06321c6c78d1d219e164c100869b1132350c274838303e9032600083650bda0ba432e805b060e02ac0648e751d660b2468e40c98bda19742f8805b060e396400580ab042e1a6c166861b221a016445b88b5117a205486787eb007e226406481851bd9032600f81bd059231046f98e291bc201fc09880330192028a10bc00106ca17b4174865d00b60c1c0558d1c80173964055805b0cba17b410b85e31caa002c72943078f2e15a43ca856d214e025a005c785044a21b419d800b060e395a005c5f11bae3784914910d057e22dc840800b09661ac219dc077044a486c9158e02842f000471785ed042e394a179c3670879085e32e82250f0a016c0de88790bd202ac73487951caa011c10b81cd102a22dc17985c2842f1974055805b037a21e43c286411caa42ec7348001057e085c309833b0df6362a19dc79505e71b8c9624217808e08943c284e70bd21e5435884b3077221ac84087ff116e14d42e185a90dc61efa055c65d112a39a42f6865d00b639641f98e5707fe02ac041846705e6377a055c1bd10f2182404183ff01560bcc6ee40ab87fe374419d82170e2605c4055433b9ce2201c2fd83f900f239ac179c1272325085e0de82171ce2201c73c83f910f21834735421785e6085c0de8e5907e60fe4202833b08f215cc43c8e93242915ce30686071d0911e623c8e88880b0fe41f981bd080a21e4743860d143d101600f87990f2e485474b8e950c1a438219dce590f0a0fcc00086170676485474b8e33185a089470484051ea6430a19dce590f0a0bcc10b80ab80020d9c31e861700ee190423480ab087a0854a978f3d080a22dc45d88bf1096049c915833b0bd61a149e084390b92462433e433b80020d9417382f1042a122c0d8838b06761aac16642f3837a0ffc1fb83fd1d463a3c2b98e80842f06f46ec8de107e60fe46eb85731ba9016e32e86410bda39a4000836706ca06a435782490e320bcc2fd82170d5237346ec8de107f237543068c2d00b623641738dc91bba371414386828d5300041b3856f0ad2158c1b2856d07fe0ff471a8ea31d021834616805b11b20b9c7058e9f050e37bc341c2c704d631422fdce7107fe374a179cdcf07fe391210bc00106ca1c4c1748641049206a410b8dcd1bb20b241f986831bae23dc18e8dcb05e631ba10bc00106ca1c4c17481a907fe0fdc71a8e8f00761aa42fd8217102623dc45591871c4106d661682e7220d05c60da81711ce11c662f6865d0352190400086af22a11b263f194fe8d5f17b4000865d0c82091491b46ab8f2e158c2b687370d62183426e46a99ce20b24751469b9d2e0b24736421786ca0c7c7388e45042e3a92341cde3000237346e983651b9e0c7c10bc217269d0b3600082cd1c6238dc1658dfc859b435c16482cd1c0919f60008e2f1bd609ac72f465d9cb639a43ca86fd258918960008e39058e3842308c04b031517b673483990b8243ea2f1c0011c5d177e3cb860d1a0d116e00083670502116c1ce45d9800238f471782191ba1174637e86708b17466c40945738c1a21e2278c04f238512e602590c888a7172c3b3444b894a14ec26d443b8316137426f80550c1a112c1e644238fa640942ac43b3838a09c2069c01f01a644ca1d5cb2916660cd459243a9a10a2e5a0bcc01f0c164d82091c01b223503be1bd8db8815b14a4816409986720e52013c1b30bfa011c966401f803e05e44b1401f803e148401386ab0159009e00f8521004e02b40aa84f0804f17442f18736803f007c4a28099130216a4013897b0b7224aa04cc97311da25ea018c5750a9d00b61be858f0af21892013c96301320ecc85f87c9003f06ac0d180270246245400f891f01de05e44b185890bda24941c489230af230749498916804f05e44b18123123215dc48a80ef004e00b41d481090062307449243a982f2258c09189190aee007c48f80ef01320ea41d5908708f6245c2d18385252624920fac2ad2195048e0bc8963084615e42bb81a3024616744a8847d0a8e07d451541238ae603bc0bc896301320ea401383ab08f6411430890c10002048a211c1a302f2258c21180310cfa12e444e902308a624aa018c09901de417c12b9087003e176401880270bc61e542d1919f06d2411467d82bd08764e4c10844b982f216c44b14453813203bc84380e713962602211c01f0132177c2ec85d107520eac2f18a1508f6168c211443b8bbe174422986a6884725ac4c0892b29de24ca206c33f11250bae2c792c083b30e1c949417b9e6e0a3c7ef41198a5e4cc205ac0d70501007e0bc896307662604077817912c606ac0d18119076619f42d8889d203e408c0bd8257113e40a404c8027003e4bb44d289a124fa225c4c68989298e12f405080b482f7258c04c85df0bb217441d483ab0bc6285423d84870b3a151c0fa82eb14524a3c9518a22823303bc0bc8963081a1842086c33f244d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e544dd85db0bca07040dd876913561d1c38d8eaf05d20b9c61084d5012d1c6e4d585e50f2a176c3b489bb0e8e0e64760449f837a06ec72d8e2f043638f2053c01d004a029c24f80a08e3328143488a008d8b3c5c1358f748d571aac53689f30e4a291a355c6ab13ce1c7c4f746af9eea3e3410c8ee88d571c843958a428d531a9c236469b92de24dc39089768d0736c41ca467d8992117232ec763233d191e4b3869112ed18f612b82a506d20adc15c8179019a0374019460783a6090a22dc6cf0a1909fe0fc8892844b2bb455c8abb0d1e2afa0a7c2a5042e0a820a4c45b029e40f48288257044a0a0c0ef80530291089622d8457044a116c13f82ef0c0e191c0a7825729161a9c33c863c8c8f116c12b932b029e4144a4593cd035218f606e823e88b7053c81f903d04ae411c14081dd0c7a116c07f92528c7b095c140814f209e182c9959051076a421c03e905e844b095c0a78185243a0da2111c2230c7a089499a463d9d9e08a47b3414f86ca1e5c00082e90c8e0e74303873506ca000417383670c8e0a04028839b0f2a053c31e92c48c8f0e6c2e0836500020b9c0c2836500020b9c0a8836500020b9c0a5836500020ba43cb8647206e1cd232cc2a51eb20b32323c36500020ba41b3856f0ba6443c39986070cfa068c32394e1006603fc05d464780020d9c3ca8f21049a315c62c8c5318aa2fa42c792df295a227231ec00106ce0e7414086ef047d18961bd945b016d185e29385b28c2b15dc94246138aee0dec34c85c88c1b4b1c304d07b25bd17ee30090828ac716342b145f1895a05b428c45ed8ebe1d6407a45eb88ce146a2f3c591016d17261b792b50725170e2c785750fb64b1a2b9c3df17f105e612b82a1209e05e4140456984ae033407f92f680df1b6436980f480cb00ec10c806526e646ca01bc061006e01ba2b1c5750b5d14e63b68daf0ecd007e00f90308293007c0a44535803e3e62282c01f15c9134e00f942288f3007c64b445b803e52620b2c01f02c9114600f8cc8887b007ca394405803e51921f8c01f2a290ee600f9530876b007ca444357803e428a19dc01f0d89083600f820c8637007c8d442f3803e518a166c01f28a50b2600f92548533007ca214277803e4fd2136c01f287108fe00f8c10842f007c9b041f5803e0d5a0dac01f259506a600f9384834f007c99d4171803e4272065c01f0195047600f90e88237007c87040f5803e179a019c01f006502ae1d091a2814b1efc0634083823a525a02cc04d047d002e1b287950bda002c02c80ab02e20294041865d035219040008245023603d4323417191ee0c749c440ab8bda000402c865d0c82020c0528245015648dc6e783f708d2390a055c5ed0002016432e8641010602941228365063e48dc0b880ab1ba60fdc2348e6c82e317b400080590cba190412292370106378c1fb84691d3102ae0008641048a06a480c40a580b2002c32e86410bda39a40008367048a0a8446e80a5015638f46fa828d0dea3982055c7410bda197402c81a90016148473480010f2a0d946368c6b18d202ac0da82e918b61c840b840ab8bda197402c81a918d61e5463687410106002c2908e6901561e040b8c1210b7e3192090c5790b1e40b42d7834f187902ae73583fd246e374a052c0010c8209140d48365063e38f472990191cc9020e02c871880b715e42c783b480b3197432085ed0002016c126808302b604847908c891cd2002c290805901ce16ec642857904ee06645f940598cba19042f6800100b60934055808328ee18dc00580590149020e32e86410bda000402d824d015639a400580590f3215bc2b4879506ca020c03e847b0dea4f92090c05b0bda197400580590c820004790824d01ea069a08fc3870af24a4a07ac45b1cd2002c2dd85210bda00043ca836511ba177c37d82e9023e0b3463b8c7918a231d433e858f08a2229463940ab9cd217b432e800b00b21484320800106ce0d9446e805b1e42093407a81a70b761bd42ef90fb054a0ba407380ab059a047e269854881571e540d180aa81eb007c73485ed0cba002c320800100b6093479081bd0a421e643cb879506ca321c6448c8b0b7e32142bc858f266216bc63d889f040e40a42f3889718e23cbc2a4405b80ee016a064c57b111102ae63b8c7917da047c63a405b8ac6049c917918f04d901661b290bb0a0a18f454b832105e6422a005c0590016016c32e86410bda08547908077232d020e8fa83210415016600f800b0bda016c0de80c910f21834055865d02e200041b282e9024234741668059010615b485d85690a3204c4019860907e235fc1e38d7b030a36340008367050e0a6407a8caf19c64c1457341218cba17b4005805b037a032443c860d02e200041b282e91cb202ac68e88f72176139c0de88790c1a182404182cd00b2178c10b88b7117622f440a87ff0fd6048471482c91c35048629c830703ea0b247598de1007e028c0908df283eb07d473c4307807645da10bc1bd10f217a432c8617143e0b2472941f58e562eb2064c05b1cb203242b6856f000215a42b191c103ea17b432e83070156085c3a085151b05085e00f805b1cb203242b6856f000215a42b191c103ea19742f68307015606f43cc87971c7218ec2f385e907a907d600084e709d213ac71c831b1c29032600f85ed0cba016c183800b0156) (ReplayFast.packedGroup 6 0x6940aa82b1094a12a42628867197e0c9c1708269000622ec3238be30006214c2948bd091772e6c00188530a522e52429c0030ece3f42134ca8d144e3f244298f6d156a2b7c57082690b1a15e461e85ae90cf0ac41a08d6d077e00aa429ca930af233f4116890306f2220c5638d291591169615892bd05da0d0492f421d9fda3c0c10e8f94894f095c15b8283209e014c01543ab8b0e0284271433386660eaa202d1cd085a1694083920f0ae2129c04684a9041a1014a9494789003074487747db8afa40123c2c32f06562db23becb7706522e6a3b8c8531a56369c3958dbc8d5301c41f69157229e4e2a33dc6f920b918f622788ca8bdb15e4945927a87230df41b788ed0af20e443be878320aa3e2a2f0c58f0b2230e22edc5b30b62163c2c88c4d0a5e30e22e9c5772009141606282512922202226ac579100216ba169c2ad05a5126e42f88830b1e135223cc75309a111b634788ba887b19e433d401d803a1f6a202c01d10cd01be00e806e87e300742f643b9803a18f2069c01d01a5007e00e801e876b00742824357803a11e20b2c01d02c90cee00e8c148637007421e42f3803a1012166c01d07e109de00e83b8841b00741da41bf803a0d5a0dec01d067506ee00e820c836b007418d41a9803a0bca0d3c01d059905c600e827681eb00740da40cb803a06a2053c01d034d028600e8170812f00740654033803a03d2015c01d00650096036915a803b0074012802b042a025c05094b7037606f495286fd0f09025e2e9846d005608540df8097069a029c871849a8ba700ac0dd81bd024e4a9224dc46d0056085404b834a88db00ac10a81bd03760ebc2ed85d31e6a52da017c36b1a4900ae0dd81bf125a00bc140846d00561784a5b86f728da0e643b887c2805700ac496802f093617862f085d301c61aa224dc92d23c200ba015c92d005e06fc0dd81ad050206f400e81bf004a06ec015849b092e028c07288c5848e1be414148c3806a4e5245fc57703e108667688f931ef6086477748bb8afa17222fac5f51daa3d941108f7c9173164493b48b78b22189245ac7210459226680f90230b2e22640c948b18a46153a457d0551e49229e0ad94a2914b15e42e44899a5764eea44ac4a50a761462444c1fb020a0a9a43cd18d1f7521d615b930290e318ac92e44a7894e2d02182c699060921b601e8ec890d7006c00b817e90d30dd465c87a090cf10149074865866a1952431c37f290109ee000827a9097012c8f145f18b4217c2225c57f08950166302805890931a7c9f74825800238ea133c26b04cd1bc6378876883db08540f642f986fe0be2411c021212d20761bc949a8797232c1e54479867611e2148c3710521206e2ff8c4690130dd49e84807818a4cb2401c5ff155d1ffe00094028fb7167c2f687b68fab0ae438847cd894a1f0629e85728f773c94487888325191e9e2bc8b348f17095c62446558caa16ba3c2c5db0ba619aa3c0c58f25211dee1b590b68ef32adc001453f8a7e4f22396c64b0e591c6e6c494008c8f32e467e427f868209fa2f2c3290a830dbc9f6879e8a3b15e422cc36f066a150444b41c1a0f634a2017c02f0382174c2f28736805f025c4a086470e36070417180d9068206b40d08713064e0074012802f0056348c22c899b1392297c28e8a2e88b311641c88859205233f44bb46ab939628fc97e41c18d5607023b3d0db0f911cf61468f728d3740a4983445986f60ddc4c541c18e7a116438d8327125e249c489836d268a2164814837b064e06b44af896f12ee15e460194bf12a6070434d47198af216ba0e0c1c10376055417646ab8342191e22c891289ab15e42d844598e361aac3b3873d08b213540aa832712de191c4a98377180625da323c9fd13160dec6018a0489ab06943b88327072a215c80f893d09aa25f222cc71b064e1cf43558647140a274479c885b0fba1d9c5368459038206ec17687130f121d1c3b88a728c8f25bc39e836f0ece1aac38d8327038206ec32389bf27ce0e544fd885920520bb438994bf0f3a15e438c84970005191e39e836f0ece07040dd91f310b240a449792d7129a0bb438994bf0f3a15e4323849712bd11663b384590ba617940e081bb0e6a0bb222cc5210ece042c04b801d00561de40d880030b0e40dc072877b1002002c2d084a508b213723bdc521077a542482847798afe14842e9801d0ef21dec25284dd079a1dfe00591cc8ef725644b7852b128d1de63b3810b003a00ac81b849101c91dc63ca90508ecf1aac38d8097068d1d463ca91cc8d571aac39ec09712811aae0df81c121e21aaa397ce6906d11aae38d834112de1aac04b872f034a1f0a397c5d30bca1cdc34d8fe08d5724bc04b810b0ba6179439b872f03620074015873d030a0394828856d1cd2398c2df919d0d551cf649b837b037625dc39086c520751cbe0df81c1130e268c3908e6306d11c6e38d8e6728da10844a3472d872223cc3c5471b9cce007401283eb245d17662c8837515e113564b7927b12bd127e359817a85d314cc9984097812e1a6c04b85d30bca414439b8e62812f07040dd8097068a135204bc0970bb6174c33582e90dfa0e6a174c09720a20ba482880a78bb6174c33581bd014e1762174c33f0e3626da04bd051093e0ba4396833f012d1cb60e081bb09ab0b9c0aa8c2085d30d14a364097936e)) (q (ReplayFast.packedGroup 6 0x2f3c5e88b15168e0dd426a9023203e52b417e86ab06c62e0c0fc84b10732078a26ac58f113a121c26a41e3965e2d1c25e839b16e21c840e28fe103c63de21d6cb5f15160e1c1d68bcf17a22c542bc855901da4ca440590610eea40a431a43ad996e03c41d68c048c1303d425345df88fa151a0b8cdaf067e05c40ef945482ff0df480d92c0826f04dc0bf45cd8c124a0a223c379216d05fe03f817e8723111c1c845c7823a4bda2e2c39d040e03d22d2d4ad10ad09d60a682748937126c7aa4599868a05222c9c763074513de8e6847d001513d6369801c89db1d8c22d43a58f92031a1d1c5a309ed0e7e2d080a7033d073e05381ba801f073c007896086bb1c6c8e4435b819e037c015435587ca2fe2007c00f12f103663488868801f0d54007835d0af21e3c1d283a312fe24a40d1894306de03642c685b1113a156c1ad90b681b303644aa852f12e103664ad836f0f2a15e48e6894f073e25a49ca80351afa25c449c80d9127e0f0e390854086bb16443c7857903060e8c1d2855b21610d562c785790f1e0e941d185b1113a22a42ad87e3030624a40d18f551285003e00783c312f215e41d283a30f22163c8fc835b06aa0d7449481a3216e250a1d0c587094a0e82009c4770a3d003e007801312f10e8629e84de81b30cd449c4013839e004c5268a530742284406c84ec874329640e78a4d074213d4527865313d5004e4bf83c301b2164c00989288b2725c41e184f517de0c9c197893f0ec6164c91389388b2705d449444f78f6e143436687c889eb15e430c44f388b61f221e1c1cf12c10e8606c89990b66227c45490290fc6018c3e989c72132276a0b5c16b25ad0d761d283a3030616448fc42f7895a05b40a591d081b3164406c416386de47ca06cc18307460e943c7857910a2227c38c404582aa03640d8400f839e2584007857912f1004e0d18942801f073c4b083a1074a003c2799075114236a2007c979001e24fc0e789610b1a0e941d0804509ea058417b892903460d744a1400f87861e3c0e789610b1a0e941d182f109ee164c3c781cf12c2171c009800f074a17141d1818d02c6068c40285af23f2250c473889f06aa0d743aa90290eee1e7a022c1cf008a258227bc1cf09ee25821e1c3c312e1164e494818323f10d762bc836f06b907062bc81c1112d0d761d283a30caa0d6c1ae91f889ef0e841d2858d1f9513ae23a917d0351073e0d781ce878713ac1ad83c289db068c4cc44eb8f220e941d083a30b261d1444644d387ca028a0e7c1cf128513162cc8894888313b49dd41cf8882073a25fc00b0ae11106220848b12d111064bc836f0afa0e7a1e1c3a50742164c3a2888f25450e7e1cf83a30d1e110497a42cf82aa40ba166c36f268909b6252876320fd09a6073902684131d241c0816109ed073e23f894e837f0dbc1bd84be8337168494c40f7830a0b3c0ac40b183aa198c126405584f21ffa029c1a7033d010e0cd81a501ee000c2bc80b1056205540d184b3057e014c6d790e30f86000400588251c260bb41f580430e26015475385df0a7a3a346b485fd271616bc437889f0fb240a440b81ce80ab055402990e300161484a8483c305c223541794053834a03dc00180b10336191c81b81a302aa161c158824f00a61c4c1298327037e1484104805502ea1314078951b172101562c38155206e191c02980b305c2483c02a91fb04d21372104c58702aa40dc32380530562094c19381bf0e621ccc0598367034a02c40d180dd1182134c79d802b04120c943b086390eca1f0c7e28f5d09d62e52129d03702aa10c413c82e680a702cc15882ed00a609e48e982f30b4a138c79d85cd0aca00ac1318101033d06fe0cd81a501ee000c2bc82b10e261ccc39881bf11d623c48148883102e16bc340826d28d60b320dfc7310e661c4c0cd81a501ee000c2bc80b1034640dc129826d102e240c44185af0b1a1a040df87410ec61e246b34681834a03dc001858f016241c20dfd401037e47b2136c0b103462cfa129c7310e661c4c81b80b306ce069407b80030162066c0d185870562037446084d31e7600ac10483250e821d8409087891ae903de05881a103462a0a058c19b034a068432380b101ee055481b87a706de068c12987130e6641e41168b3706f2169c591826d08b64e9a129c0bd05624af4176832703861ffc13c8395049e4da459040b1833640dc0d081a502aa1a0419c839510b2217c81488830562094c546857919fa34a43898a8b257a0bb42d087a9094a00043ff80530162549c13c80e484a70ac412980028d03066c0d2903702aa0ac45eb8681072a3d543e9832717ca2d9450988c904da489a340c2b110b240a4129ccfd0e264af417687ff00a602cc17982e0833740dc0cd8681206e055432382b1197e0c9c46581a50342094c42980bd072a21743fb810f01ce1ea445d48cb83422a4a340c0dd05c1094e0018af88337066481b88d505e60ac40aa805305da1ccc398819b22be094c019419b8562055481b88d505e6014c17680dd0336068c0d28587119647ec131868104d2239246ad0370346069405988cb9b5e44fc87148c98c8e40dc158843100a2033417944c5828a131245dcbd115ee2f8a429c1a31739191e81b815505620d046b682e70002438c059886705e63cea262c0cf05e50b8679d81ba84d31c4c81b81a10346) (q (ReplayFast.packedGroup 6 0x16a40d884fd11c60794907818d20e616cc44f88a920521f8c31d87d317cd13f60f2920f094a161c336819b0a4214f4005921f0b6610d444f88a920521f8c3f784fd0f52040c0d480a122211fbe68b8d75260e35da0cdc587094a066c2b983e50016487c21a80a1087507960ba819907a619b40c681e520e50f4e0b9816d07a51f162af84ad030d18ee67f8cf32722340227ec9bd17ca3b845bd42c58b5206c4162858901c61c2c24087c509fa092427b85a908fa1522124c42d0b42092425685710ae6002a124c5a111aa13dc21681a90fde012c02b845d08fa11a4352869f0016146c77b833b0c5a1d9431d834713fe17d41248d991fd5235627b842d08fa002c2b884ab095a1fbc22e86a50d3e00cc1f194790c66146a27ec4f7085a16840b6819902b21fbc23e804b08ba002c83586a509fa15c4a3c8ef709561acc1068cd720ee15e42ba8d80919305cc0cc80a709a304748e342c5858a0d962bc857717750b16162866d0b5206c41b2816d0c190d962d481b10b42067c162866d0b0e12942d481b10b42483c07e81030352028409e836509a2004c23b8741033614846768b56858b139416248c18df60a223b0c0dd014d17c612b8ca889a311dc26842c58b5206c42d088c911aa045444e889f203e40a416281750f52039c2f8834d241e23041758ced0ec21d04191923b11ed17c616287a901ce05d435885a911aa227c814889d203e04542d0920f11820bac67687410ec223640d484ad0be11d863b08d71112e35ba46ccca911ea0d8c12d86a112210b1608a8347058a236c46f45f191c217c2464c8d911912446388803307c623de24393388e2312ac38844d197f2147c290874109a123d606e81d3051123ce16a8bf891e316a425048eb895641fa473c36b29fd239697b802a910b033444248e397ca14bc5e448cb8aea232a470d1310a3d06fe2ce8bf9222a1452008c1bf203e4eec81185b519fa370416687010be6298c00848c189ca337c66388c119b107965e48b8d16f62f94297832906d6079208cc4e5178e2e2c08c8be2858b16a43e183471a261ac416248df9ae613949988d3a91b70afc2d485c30f861ac41628d62919323245bc48d989ca00ba46ac5d31721232e2bb8d9491930dbc69248c1a58e41ec802468b86621a2a45dd2af26123e9245bc6b30e823e922e2c5c5237d17b654d8a9d0bda2a923c6c3370c9a1e32323c281051217fc938460d835205cc1e9c0a7023a191a162c3d31a7a0b1468b43d38b1e0f4c69b8d030c1a34ea1e9c58f058a49ec1e98d0e858b359416247619a1a344468a8761198d22b62d4887a912b008c00b8158911f49ec5c1488d8d660b522e3c14d0b8e028209bc1370541221606e802a90fb00243e74833a8f211f49d84275895209d21acc36d0aee0314349887d278a155422288850fc620cc1ac487d86da227c454882d0fc60d6613983591ad509ce062869304e521ee6c885431fa11a362bb81d8877f0d040e882b11b5e0cb41df94df04b2052c01546458c8a1a3437546c986d61b222dbc3170e1a296a2c0c5e72046227425fc591278912462c085b7092212fa1e3c3c709c121be3de931290d31e54216919f0b464bc42b8425f8af216c483d92d6845308a412f485386ea1732412c5912166179a34ac69517a11dde349881c8d2b078c3bb882508fe2eca343c59706f611b42be836f0b9208b41c986950d0e215c80f92c925fa187c428c701050d20960d28b1506f615f42e4868f09162f32360d03705620da405e824f11c50a1e36088c7101104ce3cb9092804f038c385836902660a1a007c00f004d04a600781288f9f003c3e74717801e1c5a3ebc00f0fad004600780109013003c43d47db801e21f23ecc00f11e91f2e00787ca802b003c00a478986de419c35987b88eef078c0d78b948ec31af43aac68f20ce1b9c1a9834f20651c6e12888088d033b5c4e546398e261e6a264c0ed021e1fcc3fa902310fe4a0405b41e3979618e40f18a8b17a22e542648bcd0e362d7c240947d0d011c6e2648bcd06de15e41bc871b1a4a2f4a38dc5790ca62f3c45a8b708993126c5e985a709922d7c84c81570d032d1c9f38bb28993126c5e987950af20de43e988a5218a217c342868f168e220c5d980e30e1616cc2c4842d08fa11742648ba50a5a2efa32cc2570f2a169c22d86cf28c20da482f870d062e1db22b7d1d50d020bcc2b7836723d10ace12b93cd2656505c06582a50cb2052ca4582b30ada3672340c2f31182191e21a91e8877b0ef42a390f68a734cac29c46398346078a31ac37315e1078e0f181b08b33003c1ba83890af216c483b889d113e407c81493bb102e1e84380861f0be61a2445644d586de22da0f1cbcb03c613545e88b150b2215e42cc8bcd165e49dc2d88b471146095c3ef8bcf253e1a1434793e9176516662c88579179a2f3c93b85b1168e227c81488970b322dc230cc1f92882039c98a44d595162f4458a816916bd078e0f1950717a5078e0f18bca875b1b4482f41e383c62a2c2c783ad09aa095c5e88579162a52b485844d589aa15e430c8b5f29de2f3230ccc0f03b230ea1d6c1e3075a095c3c58635162a52b444e86188c6b1e2c12b8c3f1b2e52b444e85d28c331f6c5d941e39796078c2c78bd1168e49dc5e644d5987e33d4a778db2875b2a2c5e88b1516be540c26a41e3875a) (ReplayFast.packedGroup 6 0x11c6238892b0a2925fe442818510eb05bc43a497d8a2e167c3df497b83a6258489a828892f3425427549779c9213aa3eac75d0fa913ae12584eb048525ce12582430c0a473a4b8cb67112e2d4a388c28905021a941b188630e2201bc7d2496f895a0474495496b8b8620946768b1e92d332d42b942298bc2147a10dcf8f1faa086c7bc421d843a08a477782211f25259e76c921092c701f4039824a92c3074c122495f84ae4a84827495b857600ca4acc24b0b3a0f7c23e842524ae129494c821320fd25064a0882521d618324abc39900b9255660681f11999025612b904f0c1602543534953a4e60a224a8c1d128aa411a4a6c5a1033e05cc4a6824b129f09140e980a2929b16841098f3d0a29252683b8947963e20945b446b7904a2c7c1c389468417422c98092af04164c2435b4947893e41da2e1cb5d16a62da42e18b6683d316740c4827903d224ac37f84610ae110de5ae852d16b102ee12d802b086e02ea4a2cd47253110f63058285087a1a9a4a1d073160e076458c494198022fac0ec8bfa927f2c8c4128b02927b319c4128bfa92730a0430587f0926f00a400c8158926753848c5460b850a182c14049318432504c6bc492f826618fa170d1490dc218fc17049219256167483f892100160da2496c4e512522c7a495c56d2a1a0da2494c58f20ee06441a78b87183e2bc461240bb8056221405d49278af215dc67444d38ae6134c5fc45e189565434a35803287cf13942f08b1f200a076444f8c1707ce312a492c16f023a427a491c17702de2212490d50d0a2a14641f2908e8bc317842d8889d2046179c61c81d91865247e0d1805c923b198ca9d491b8b3e4c4a48cce5d036924560bb816f08ed218e3d7886292271b64037863f283d232638f822c90c721241f847898a5e0502395c763064513b62cf84ec86bb1d8c1ae46f1a93a0a22275c6050cd11346a5090be88ef1344068802a877f0dac22342e184b60a120e7c7952079066e1bd8ee082331bf46bc405d8b5206c408c87950b3e017425285870ae210d421984eb1afa1b3433681cf21324e541df9401073e029c1708023029a1d043ac875f07e2039c23b819b068e062c3788521231202c439544eb8b52046402e81b10f2a167c25285870ae210d4336839f09d64e8a395c5b3113a2a0c53e8a8110c629e235fd46b07e119ce142828900ae0472306c59123dd0f4e6318bf702d232421dfc60d0375073e2d481cf0361092635f8914839f017408c87950b3e12942c385710cda073c2908435014e066a0e7c11900ba1e542cf84a50b0e15c43368435014e0e7c0dd80e7029a062c05e87fa80bb16a40d88249023201740e783bf0b5242646be83a3298a0d1c3ac875f06ae121c37e953b130a02a46bc424980ba4e5408c41cf80ba04642d488c3036101762d481b1023216a43e490bd077e045402e86bf0a42167c85f939704921d64339909900de2f8c5b28379114a1a1417b81df039e0a2202ec5a903620efc08c85a90f9242f429090bf272e1d64124806f03020bdc0e78fa70696077c69784a108de0f4c0a8809f078a0172124c5a90f924e5c2cf87950b12038c385872b049210b485446bf8d3e1e22267c17702de00aa1dfc5a9036204642d486bf077e133c34f83a30ec61e265c4833516d50efe35f81190b3e16a417b83bf099e42641d186530eb21f2485f806f039e077c395867316ca2f8c1bc951911491cae17b88c88ce70cbc5c58b870f122e02267cbef0d7d0efe2cf94bd0ec61ea41df8175099e19ca013c63f004d1afe08c85a912261cac1d187630d7e245634f8b7c8d7f42641d18763298a0d1c35887a509ce24647f38f910f921ebc2a491310dc624547f883eb1fca3fbc33a86230d7e439248cd0bd068e3fd2395c9191a2635cc3958d629233359468a871f1a1d244e08c85a91226194c3e490bf0d6616cc45187df173a2e4448b8b98839f033406e81ce922f1a3c37349158d3a1a841f8801d0dde5002489c2f701c623260a288c90375244656c852f15ad23de3a38a9091b72a849638a9a90cf2b44809477d8abe48921d0d337220e0e821e8c5cb0c5a0f4421243cb87962a2234fc7850ef919ce15883248c7f1a9434f803289a3134401543cf8b1210b427c43cb8a5e2a42115c5790aea2bd20f2c7650eba404208cc5a9036216840f282f70232038c0a288c90456067a114c229043908ae0f28119028a16a40d882f7035104662d481b103ca0bdc08c822b01ba06ea194c7650c7d08ae08c83290b5206c40f282f7079e23dc0d480fd03ba08ac46d8548845707740c5855f05ee168428b85190ae60f8c1e5805d0152219c115867291ef16840cf46738316157c28b851907ca19cc0b281dd05d9130638f84c0879f16a40d881e505ee05440d485a90362168408c819e87970f3c1e548df8ffe0a0231dc00129d513f637d828482330ca42d481b103ca0bdc0cc84fd0232152431d818b0ac21d840ee88db883e104402e41198b521f0c194811911c63f4208cc5a90f860ca408c88d9822a3f4208cc1e50b5206c417b819909fa23640c585610ec20774194817506fa505c1968327069623d4342933f023123662d481e5036218ee0cc863a8fdf0e1c55e476182e6029c08e80ba8c7705441e944fd819a1d82194c5a9036207943369037019a029c17042c5971a0ca45bd41e5858a)))) (q (q (ReplayFast.packedGroup 6 0x23f413a85a9123e161c02e895706ba1de42ce84810f7a129400584b900261446290874110010d5e288875d0eca0d5a288d33906420f8c4c0435d89ee0d7226fc4a503321f043bf435d894a068c2ce84a10a7a25a41ef84710a2905be4bb816f267109d605d805d12ae16a413a84de84ef00a44bc90ff2182175c82387b484eb12040cfc19f0cce067c2a4835d04ee09d21aec17506ba1efa0cfc47d0a92067a26fc4df090e16a426f80bb00ba255c288866783460f7c18cc2770f7e00643b189852a720c8a13bc07b29a243fca8781330c160a0413d831904ee1efa288c5a909be02ec02e895711fa23d428883d103a2090c03e888c87a30f4446e83df0b3a00a433390ff00fa258c12186610cca09e42f083690ce70c0c28f46678f8a147c3df938f0ebe092c332866687a30f7c2b9851b271e0f4412588630485144602e895709be02ec47e85108ccf1efc4a981d10bc2147c18186be8a23168447a83df037612b45fc851f271e107412544df92ae16a43ea84de89fb01ec0cc90c12a1e427c37b824a89bf017447885a90a92002c05d895711fa068c25cc0b100521de41aa85e11256197c4b190c086ab167428c8355060626d213ac549033e1efc136c59d297a1d8c6c4419f92ee23f428d816fa71e092c31684ea817705bc13680bb033e14f404e809f04ea11da238c7630f7d067e05d877f02dd02ee136816f12ae067c25c831d013a027c333897f0b0e062c050814d0ce6096405d86ef0d4204cc140803304620f84194431d894a11c42c3866d014607fc459831d123a0c8c1b183cd03ca1c2434e84e3030a0a1225cc19f04da05bc478809d013e25fc26f4471924612e4a12419f84da05bc02e895709fa1ef44c985210a7a11c433680a300ee01e448e859d0cda0f342c384a5033e147c3a0851109c60554400c5b3113a227c811901f205225f2288d45f2212197c400447182de255c13684fd132614f403a90c92312074c46040d5813e02742888c0b211e03540c5933706d20f0413c84710489264e24384a50cda028c03a807700f2225448e851b0aba0f3426e84db02aa442227ec26d02de16a427e489580ea01e494c44fd89fa14f425044fd894a13f402484d300ea028c83f83df229631f420a8185266d13f69e0809d013e137e2c385c7031509b60b784f702de01744ab85a9112a09b427e853d09bd13f6058800b132213f437d86fd06c60a2412581d3040207fc1ab892529492646491897f03fe33da136c4a10f7e14f4136489582de01744ab85a9112a14f446a84df8cce253a238d08b094a084c03f8515212a11c42ae85d718161cdc26f48d58a7a12944a7907f0cca452c41b843307e21efa44ac16f00ba255c2d4800b11e21ef40588895079a1bf437a859d0ef2092c8458c7d08f6159c21a8521073e16cc44e889f2046407c81488d5237226363a0897d92e62c1c9dd8b6892e7179c6178ced189e306c9838c4c91ab235403f8c0b031523560c284a509c61c2437e836904f2105a44ac01703a6105c89082428c0f005c0e98979082e18c4121440ba9c613aa0b7c95700ba16a40b7860712e6038c38588950096124c20589151319225607188d50d4652cc44a922a92e705bc23e86070f52244c0b745eb8b3a52f43b185ea922716a40718549257210dc61488250aea2f142998ba28c0f05bc02e85a90c0e244c249841f0816027404f847703461c2c2568c0b12f9244e303816f12ae16a407188d50d46529ca5980a3112a1c2a46ac54901c6002c2ce842d12e61c2c2c4922b11aa15c43df93190956244a4b9d1c30972074ca88832d0f7e1ac4388460782de11f430348f5802e074c446460782de12040b789570b5225dc2ce947912e6452c31b897900fe4ce20b7c05d12ae16a4303899111ea102c04e809f12fe264c37d84fd05120d8c08e823102de0c724c9c59d0f7e10f44c2816f023923d62a493c10df61bd447a80a3238601e416a84d293231f544ac86fb0dfa02c41ce88f5049608040ff892512fe13f41b1825b06421d74019495987be256446e841d082e092c0e981ff124a25fc4c6c9850f7d25664a7866511d71efc2ce94bd0ec623ac037494f92b2105a3ead3c10dfa02c43bc86b1049608041ab84ab0fa925362ce83e308be17842b846078b522634303841f0a91181e4ab86070dfa263437a8487129911c62d08470929b253c2ce82d5129a145c88e91c2929f102c03c908b129d263630386f50dfa255c2d4824b2116520c2b3c59d08f60b542b382130a2d181e2d4805d12ae1284303841f083a105c12593cf131707543df84a107be1674477807f0406178428f914b07e210cc41b46078b5212841ef89571312181c210809d013e261a238c16d023a11c24c3c59d0f7e1e54477824503a207544c3827906d211c484749878b3a10f43e2825b07e21452303c5a90942262402e8957130e181a363c8e30d8e30a2446c4170486198484a46c7837e223436349878b3a1efc3ca81a3130e01fc12181d104f20da418a892090c719940e885e08c0f16a4250898902b60f7c4ab92b90b3a16a43df84e5087a218c12c8607185126261ef851b0ae6452c16a46078c0e0e7a431c82503e22d52114c59f082e092c9e781d511de218c101822892ef422c4bb4607a98a181a4c3d08f11de0da413c8242930b167c3b1851f021a1f124c0c2b906ad) (ReplayFast.packedGroup 6 0x76237801c864b430487f828085b30e74a02839a84f30d149e7423b86ca25244a3838703220e24604421b84b64fc20dec75d0379079e2ce866f0c0a18041cd9287069225fc49183e5010a0c4499c401d803a017400981a30b52121c23081e5801600e66df84e50a921afa00ec05d0026068c00e81cb007223ec31587230dc21e6412d867909f60a0a0dec9230a3d00e611d82d901ba007402e8013007206f40e584bd03ce0a0c4bf892306c6096c9f281e5064906f600e8039073a08ec16c80dd2292072c02e81a3120e082c10d827903ce06f405494bb07be107c28d41bd834611846df81bd0ffe35e210dc23b0416007401c839d05b2017400981a304350b6600e81cb00ba004c2ce85a90072254c142825b07361b843f883e30c66062c2af85150942107c3d8423b80ba004c0d1801d0e4608ec01c839d05b213ee0e886b308c236fc272892d076e20942e142d9873a16742d4828304b61b840c486f505b108ee3d881cb12a608ec1cd401d8b3a004c02e90bd0f6e1b4c1cd801d09f60d240ef867323ca0d542ff86ef830a4a1a339c05d0026068c85e86d309f600741cd834903be22ec3ca86ef043719cc05491c50f9a086c0de46738bea19ca27dc0130da600742d484fb0cca128227dc05d0026068c85e859d0f6e1b4c00e81d50f2a16a437781890e12508425084610f9a15c427283b709f63f42384c1890f2a091c37ac4a108c2027472e88848ddf004c02e87b10f2a068c2d484a108c2107c6df84e50d7f0edc7e846a3841642f49f24673837a11846df41fd84ae416ca8881fd12b606d215cc20505720da2333c65d0f7d18262cf87af0a3d05e684390d902f208144bf43b9a1b208141dc45eb8aee307223bd0d925e611da181c07b211d009e2f5839d04ae50141b4830312560f7c013430386d24734a028549060517ae35187be804f16742b98105211e147c38690f309b6417a009c02700ba004c2d48517923e11ce23984870f7d11d62ce8257125615c42b9810508ea06d428b905e8ae7167484390d90dba20f48bf851e88e715a41cc81490b3a095c00583690f7e1b44843905f020a0ae449583030a9236fc3368473036a145e15d84da85730ae4103860889b7423ca8b851e86071674490892b0e1a0c543b483e30a2d009e009919f0ebe1d6402e93fd020a039c32e8257214a1ef43ca859d073205241b480271256423c18183d30f9a15cc27285210b66227c81484631cba0624827868509b617ac306834f07021e845c545eb963a225c868871f1825136e5f187a1069e0dcc9948c1887a719748cf879504ae16a43af8759004e12820dec4e507a606f21dbc6f50ce50d762f5898886331e541db41eda9c60d72070c3df0abe31f48a5907e802716a407084870f7e01743ca80e108fa121c1ef859d0cce0e6400985a903da129429e87cd20fe088c10987af106e31f421990fd07e20c641e08d7923ca136a0f6c05d01c211f42ce86670732139448f86bf01ce11bca5e869d03da2c1c5aa83810c1907b641281ed16151afe377801301c201741cc8667123e11f427284870b3a1bd42d9889f114640a43ef820f0d7e1d8ca5e92270d6625c4412904b1631083e23e848707be167438489230ec652f40bb843d0db2083c8a34709890e167410594bb1af21074a71866b0c0a45aa37ac52f185220945ae46ef81c2247c23e84e50d391afe243820b1312107c20e8d788d3b2d944128b1a8ce730a44128b6489a7108490383ae87a7134c3c483d28ccf004c48f85678f4e24fa269c7a7127a0f4c2b3882518c2134c635456797ea2ffc269c68f1ab90f8664c819118fd0eae8ea816d073e10d43b0435d8cd60d562ff93d2827b0f84316851a823b0d8c09e811c8653167ca5e4319a38a485c8f1422383320c6208cd25715d10386111805d002602a42d4839901c21efc3bc86fb0346543c13a807d0231038602e8399044611bc2ce80130152002c2d487bd297a3e9433893c104161d643af8d790c7e1e9c49f84690b3a06648e685492156145c0d480e10de10c6600c88fd29a201ec871950f21fe4a82111c0130152088a13ac7d10f4e0c62111c59d002601742d4839904ea1ef43bc86fd0dea12041948119044648ec105847b05aa1ea42b384350a4216cc44f9029113a407c811880d247616a42a4866d245a0eac03f898d0a3d0ca63d381a30fa20c660de85b1113e40a418c930718d620945ff431998b620945f64275a782247c00591cd122506f6634882517f9042687c90950c6e46e205dc59d014601e499c84a1229651e205cc1d329ad01664958354802702ec009807300ba255c2d4827519b600a456a950f21fe04242ce83df0c16411c14080b9000208c402c827b06ba04cc6df831901ea06f4194435d91fa24ac33942758b5202ec00989570b42066413a835d090e01cc05181d300920a24350835686bb09d405d81990b4216a4009807312ae121c05181d300920a2437b896121de0d7213ac0bb033216a4009807312ae09d427e80a309a613f60e9804905020d8c93587be84eb004c2d48957017616840cc8275013e134e0dd84ad083e134a13ac0730146074c0248289103609d4863835da1164ce213ac97b12c20f8c82e9338802709d405d805d12ae16a41ae8013090e12e62ce80b1001613f41ab4013923e09d425280bb002614f44b440138176)) (q (ReplayFast.packedGroup 6 0x1cc56a90ff0c1602e205dc24303aa02e605d87be813b11c405c405980ba00a41a185a900b223c404f809d12fe0354118828106c60d9c4928471064103561a1809d12fe027c07081d507be03543b2831f228e0adc47240d58b3a0354019825b0879038632382448173451c19180b9219103563ae94d881771674a5e875b00dd016602e80290b52016447883df0176199411987bf0b3a52f40378647095606f205dc343129e14f44ac405980ba00a41a185a90486092c0ea81d300b20d0c125824303aa10744754059a0ba0c7c8a38323056e248c0bb88e48053247c05d802900b201f47a5950f21fe0c9484a90470bae0af413d4059923e02ec01480d500e62b5487f8325208e00044788cb5083e016206ac95704860744478891f0176255c2d48cb50f9a00641e840bb817623c44ab891f0b521efc1ef809d013e1e5420f842101c2262406a8986817723c402e85a9017604c44c4841d082e09e44c541318b3a50843df40bb80ba255c47888f50b52090c125800103aa074433088d50bc21074070898920fe440c18a924d031500e621780ba803b2b1454c88bf1585004e02e801d00260e6c098803904ae04f40ca83490b8a00741d68038832b0e6c12b93cd05b232c4a0b80cb028e08fca458487001505be84386cb04ae04f40bc80f506920e74a02413d82664cac1a4413180ba004c00e839b00720eb404ad3ab04ae08bc0fd81472796221415d80f480730174009801d0736095c01c809502131c2c0718938812b00e402e8013003a0e6c03dc2572a2201ec38580e3028e000420481b480f70d1412b951120b6421c86c84770c6e08bc15d821b0065017e12b813306d246fc03d905f0c16083201cc05f0072017400e80131cd2095c1b4810501fe0e6c04a807b11be0d2204ac39b04ae46fc237905e810b041407f859d0736095c16c8cb1282e0a041da81b5031244f4256853d21f901ee06e888508a20adc1a4405f80ba007412b8039020e004c2f881b505761c8c1cd834512560854082908d0b3a139c47883eb07be11bc82f822f046e545c26d93cb22be0da47588e9b1d8249bc3538ebf0bd21dcc1ea403980ba007486c80130736421c31b803924b6095c47883eb07be1f3404a893321b20e6c843863724b6259c36b86b3211a095c13284e70f6239a406e818503120da40ca847504220afc14c82d9196219bc16b805f0bd21a142ff84e50bb6227445187df00f602145f2929f17c10216a56892880f70f842fc81c91026206486787eb07ae3bf41838f5e8073017400e8013211a0e6c12b8f4d068a24ac47883df123e15cc397401d803a11f401c80a9003a120400e847d003a01ec216859d002616a400590890b12038c2a4857108de3f4437892f9086e44ac342878111c501ee009801d01c61ec203acf8f293e08847ea923d027a499a01cc01d08fa00742408039003a10b42ce805d00261c8c2d4800b11fa422448f8cdb02de1c2c1a289368073007421680392632007423e80130e16038c91587b080730074240891f003a11f400585a900ba004c01c842d0b3a1c8c8a489072112038c2a487b108ce10bc28d40398b3a1ee427a86a503aa038c144401d80ba004c01c84bd0212247c00e8075015252ec1ef94fb247223ca03ac0130b52247c03d8075090e118c0f240758b52247c02e807b0212004c01c84bd0416167400e92f90f62121c0c2856700ea1be40f3862f0c5a4ce40ad823a80f701740098039097a167448f801d25f20e2c03d8cb511e21f341ef84e50bb6118c44e8947165a250a03dc5a9123e0174009801d25f200e425e810904161ec441b84a1030a06242b5845f00f601d42b3407b883a104c4798fd109ba056c3634075843a01542fa40398072042448f80750032547c2438013003a017497c80e709f600641ef859d010a0e6c03d87cd09ca176c1db889d113e228c81190290fee043c05e87c50a3e1d044b985c2810b4c041a4823c80eb00e41ef8109003a31f4042923909ae01d44794085807200741ef8109123e017400987b1026225fc491839b23720c4404241318f6204c42b3407b80f60c34192827b2a1d00e600585a9123e004c0f48463007108f610c940f1af107a608480a9123e0174009801d25f21ec413a813112fe248c1cd83e5010a46dc8dc41318692082c498410980260174084811d868a0e6a084c109090e042402e80130e46247c00e92f9023a32d43e684e5076e07a208ec5a9123e004c00e92f9021220dc2b58561086a0f7c11e809d013e107c01588f3026204747e8423d8f62061408e8fd10a7a13940f4c5c307920f9a08ec3df0a4223cc83f815b07421b1a084c05d00261c8c2d4891f003a4be40058109196a16742348463267236fc3a084e5076e25aa084c91f00ba23c400580130e46007497c8109085e0474845845f1b7e139435b83b70b85042600587b105d204241cd411d91e614448dc41098e46047411b908b02121bfc8dc802304fa1dba08ec189030a037439181e90cc6197c11e894d0bc22314042811c85d31ec40c4818501ba1674005872325f216a40ad906b05aa11ec1748fd10a9210ec05883cd09c61cdc2eb8cd1047510ee97c87b102b6002c391823b046e20f48d086fe85d3148421d86c6847708ec1b2849f12aa251c174869c83d307a412342e985d22d52337c76928be509a27dc7a71281) (q (ReplayFast.packedGroup 6 0x17a009c05d0032009c12b802901fe0414009941708a20214005401380ba0064013810701ce42341cd825700260d242f881b51e362a5454982bb0bda20a41c49517265214844904029804e0064846859d00ba16a41cd82570026421c86c86dd009a0474995944f24b6463448393391e361f340148a94809b004c0138019211a01741cd90d9069208bc9e58147123e06240c28f1b24de2a5482680288097095c15c402780ba009c00c87bd0b5251f423940298032004c84386b3005206444884029843e01d2013c05d003216a40138149067e0d1497087be804f00642d480270f7e467c1e981cf062a1f32013c05d0032095c00985a90052052419f834507964b84a27802715d6012c54a402980ba00642d480290a2d012e60e80748053006412b8013214a4ff432e83cb1522039c568822b0b66227c814809d0c1a0d3c1c0879f15b5006602e801900e6247c014804b097a0474252801325d2082c53e8a930af201342908a85152a29dc1ef81be809b2a5402680bb00e900a648f804b003201cc00992e9152a00a40bb8a848053004c00c805d00e6012c974891f152a038413084a50b5e227444f901f205202e4090813d07124ca406a80e70e4600a424f404b8162017400c8ab7090e02a40e883450096028c03b86fd048902c603980130032017448f87bd152a03840588177a64a29da070c4811e3502c6009801900ba2a1403987bd123e2a5407082610b5216bc44e889f203e40a405c86b302420e246dc932902b6039c80f93bb0e8202c48dc413d95922b2c9838ac081630e241cc80b124762262090caa515364c1c55340b1873202c466d84b8816319b42c3800b239a0e642ce831d016226441ab818b02ee171a070c91f00ba00643de8073002629f4549857901aa2a1454a93250bd9035613085af152a227c676902911ee2b64567930715b502ee994828f155501ce009801900e616a41e58487017501361c1804c817715247e84075954a4cc454e407380ea0064a608073156e006204ec8db154d01d602e8019073201cc03a86f7299901d60e893cf048a01dc03a8c9b2a5e0ac44bf82e7208e096418d407583a24f3c025824500ee14d4066895080e7006437e801300ba006411583cb00e62a545488ad100ea1d0435885a90732520c04e40b995564bf41c38a98813b3fa4805407599da0484565404b80960cb4a03407380ba541c00c4055844e3de2014c39b0416167491d91b7061e147a00cc05d013a0e6c02e80190052082c2ce923b013a46dc187830b0a3e51ac0d1856d0d4646fc7a582d4805302e42ce809d003200a425280730a7a41fc02a80d50b0e225426b40558052129400c809d002601cc29e907f0f9a0c4c1a488fd00aa537407040558f9a14f41ef859d0f7204f427a83c10e6605ec2124029813a01741cd8019013a061c91c85a9013a061c2a4841d0032027405c8013033e06f400085a9030e1524776802901c2088c03a402980260f2c2d9889f205208ac04e86b3039645242378735017601540ee83ab0052087c54a40bb84562a445689017017506f62d4809d0172061c2a4841d0be9067e2ce90bd0f6e1ee41a484f503be17d41aa85fb0dda1bba0c3c01307963f4206ac21d01aa08620bdc84b09c103860bd8a7c81ab18b4933409d803216a404e80d5094a1efc105859d247652f431b94770c11035604e85a900321efc2ce805d0732038409e8d790152035429e8894827b167433894e30cd614f41aa83c10c0204c60c284e081c3004c53c40d5a40e462c0f683ae813b16a43df859d0172004c1e5805d003208ac04e820b297a1d8c359863728ee043454885b3113e228c81487df209602ee569889715f9027602e859d0172027400983cb0732006405d9239073203544ee84d281ab53ec107835c817735e4a71866b0c0a200c3008a9115a21aba05cc013003229e204ec013079616a402e8399003219c40548549186a29e2026c3871585007635e833c8033007402e80190e46068c65a804d0f9a01ce2d4803980164734250401d809a129401c83df0b3a14f428a87cd0426056c2c3805d0032068c23e8723002643f41ce8dbf08c205ec00e404d80ba006408e801315221ac45688fe08073006447880130016017408e91cd150a16a42a48a910d62219a014caa3153207645544019803211f40144019807200a402e85a9009a01cc00c920500160d0c8e6819e80e70d0c04e807309fa028a04ec4df033d0136026803900ba068c66d404d801600e402e85a9073225dc303804d00fa4e3c4bc863104ee09e42d0819912de147a026c399009a1efa01cc02908fa00a42d48039013a08043df875101c610b42c48319095618fc378409d807200a4845809d204228c204ec09d0072422c0148a310c6e038c170409d80ba255c01c908b0052167ca1088ef0452080c334805981c60d5201cc02900ba16a401c8343013a090c12581d503a6417448a8322809b167c02c40398b3a255c00580290b5202ec05c804d03a200e41f194790c66470c28f91cd0abe12b40718186807316a40148957017602e40268039085a038c05182e1263100e605d80b9009a07bc01c40b98b3a091405c87bf2486038c38840bb8b3a092c27580b987c618aca3c40598816092a014c05d0b52247c014834300b202e403e8f4b2a1e43fc3058133042e0ca43df40b98176) (ReplayFast.packedGroup 6 0xa400284ed03da164402e81638aee16c407088a90fc6058c12f836d17c647cc5c54163969e2d340b18b3c80bb00142cf845b0ebe1d6410040298b52084c0d88213043616442bb8029173e2f849e2889f205201a45f34029843e12fc44e901f277622a43f18213000a16a402e8029024a013210fc4bf113a24340024213843616442bb85a90356004c2d8821f113e228c5f08a9516a221fc3fb87df0425087e10d81ab0b2215dc2d485b10422227210ec36d0c29086e14f848f0026164410d8be704be2d4210dc013000a16442bb8389043616c483b90490c1a097c44e88a30d66039c5498be30fee0a9c3a38b8b02f607e41ef8b35100e2eb210dc3890aee2d3c5a685d32092227444f874720522cf444b8ff7067e2cea10cc6cb2985085e252858702aa1f347a04213818a1a4c222810f0dce109c07386b3106d08460e984a0837f12240df420f84ae035c305420b8002012a101c36d1989053e12b80d70c1e04cc305814e840303d430740b5a74a18ec05a405da03e4eec3a092fd0d66408c655815b1396039c355805d1fee08140fc9333069a0c6c43a80d30316157c2ae88e10ef901762c39023203e52b4355825d040a028402e818a83f70ddc6b541ef8fbe4a7a0f6c59f10dd07a619f814883bf52b497d40f984ae03e20eac18110624b6a0c0c57711062154972400583aa2d6c1b281d503022a1c002882503462c420a0c14100c507762998ba083ab07540ee81df018a04245b341e58d6611142138836821315dc08441df83ba07540c0800503be2b2a0eec1d50302004c59c41d5800a06040ee81d503c9079e0d18b1c83ab15dc41281a303a907960ee80130aee20940d18b0483bb077454981df84be16440d18a7683bb004c53d41d5a60a2c720e9c3df02f5072ea838b6883932c7496b8b04837f2c6c2998b0e837b2d2c96b8bde833f1bac0cac68f0d262d3a0c3cbaf0a5a2f220c0c1ab000905ee80f90230b3a2cb465593bb0ad6229a0bcc825163105de2a48fd102df20ac5d5852f174505ae3c28b7c80db1594419401980da0062094c5230ac504861c5833281ab0d8c12940bb8bfe19ea058c0130d29021612b8f4c80ef1e3c13340198c4e04a2008c57906de1952002c00509ce01dc00c8085124e0042034c68f1b8100465b38b69160e0df42c78197197a2bfc2d8889d113e22a481190290fc6064c034801080bb21d4069401986ca001403b801900ba20942dc8be702422a4a02ecb11163e15dc2c781d90b622c6445487e3012a01745824077810a02c403b8591124e16c445487e3113e40a45ad8b6706de097c3cf8b390e262d94166832706de14748f9833916a62d549eb8b2280ef02c404280770b722eea03bc57700ed0176247805c80ef02140588591104a02ec6be848f00ed02ee2d888a90fc616a43e490bd01761f4c5c540bb8fa60e541978be2816300145888005160e021400280b1163a15dc2d485931616194c58d869f07862c2205cc8a90fc60252058c379163a2c6404ec68f114902165ab801999ca001400c8013108e1644412808515b9006600c8b910162123c04e40b18b22038204ecce50b2216c444f9029173a2e64347863521a22db406b903717261c7c5cd4019961a001606a81a1002600144938b67003202c404e8ceb27ce327a058cab3158a02c456640198b4202e400281a1017500160d0801301aa05ac00280190fa6126c42c8b51177a20b438d401989362a52002c5a1017205ac06a83790342004c00c8005272a0894452416b8342004c06a836515262d3c5dd80051abe0d645f38d7d17bd04f686288a50d1e2d0a090c1d9091e2f7a06ac0d516ad042612f92d70d32155493a40e197222e7412f8b3e81ab068400980d50f52039c5c88b9d1506141459f40d5800a2a0a05dc00514f902e60ba8d2f297902c62c7825e813b357c59c409586f235aa042cae104be2ad203dc32f24f60e5c1b6838e80ef004c5488a7d150229ec5438a93065e0dbc0b54075a09201365be87471735009e2bb87f50fee21fc45192e4800b004c002804d167d00160098005004d01ce124818080bf174c44e901f00532d3493d8b3c804f0d940148d5f004e2ef2014cb4f09362d42002c005003216a49f94027a7ce2f9a002c013000a00642d48ce5005206c402f80270fde412483b874719ba1af46b7405f9cd24e5c85f84d108c214246df88d8800b004c00c80050d5a0d947ee805f177a126c5dd4005802600642d486ad1fba06c425084d1272e42fca6283eb07be23f428784611f1e3f1418c8ff3031221cc3d88f19210210540028fb680bf017c1ac93e71abe370a02fc57700be34940cb836f19821af464e405f99861a3c662404d97222d5c9828b9c8053329c69d8d35260a332a013cd7719c232b49828d60803300642d484870f9100662d481b111e216a486d88f10dfa009c2d490fb0f86040c1a382490b52531400c8463015236fc6bc85491b323e72013c5a9004e47243e1402791e216a486d88f10b521f0c1a3824902e6167436694c50a1a142437e8019015246147ce4019848a4864125401380ba0064013839b0026095c03d81088027017400c80270736004c014872302de03fc08284870016017a014c019004e004c02e839b04ae1b4482f80952866175c0ca83488027017400c80270026095c099817907361c8c07f81051cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac95940eba06e2e4c38f8485253a192c5c7404d96fa0e043ca81cf0556013442086df233e1d045cd80eb0ad2095c2f88889054611440f5816b060103ae5cd856904ae2df4347857d16520d2c198864d286e234494e810506e61c4c5b6810908a10136347857d119e23e4a54879b16da095c3ca86df0ad22e6c38f929f17262ca4336888908a1003e0078bdb173e2ef45f08be708da0dec0d28b1e801f071c0268bbb173a2f640d6800f01d22a4c1be859729de2d9c0758b4f032a03146b588d30d02215c42c885d0d66039c811901f105a1fdc3ef8cab277609c4089819f02b61d041139053166903ae54994ef16ce535412b8b350b4a02645f1400f973a003c074c1a51639003e5498bbb17160df42cb8173169e0654062812511a61a0442b88590d721ad407580e92046407c416887f19564eec138844302ba1d340074173a9de2d9c5c5812f203e4eec3a38be2825f095c3f98857119e4e844738395166a2de419381d1208e4f2c05e868502261bac0438641279d01360e381dd025e2e5c0df889b17222df40b9868f0afa07b446788f90f36013448788111956056c3478b9b0e3e54745c987cd171d07b680f804d809a4eea0dfcb9111362a0ca778b57037e2cfc96b890911f2093ca5641bf950653bc5ab94d5165206fc34788cf253e2e6a0dfca8329de24345ab412f83ba071c0df8bb5025e2e040b38f5510ae407c95b8bb8825f04bc0b3c1a5162104be1788a871eaa215c80f902306de252c0c18597204e32ac9dd92fd01d603a40ad87410c3e1ad40978bb1098a2ecc7928bb8825f15ec83c87271eaa215c3c890790e021f6c402884f0ab613bc097816683cb069453b41dd83ba06b45cb41dd838e06fc0d68bb4838f2edc5ea81ad151e071c0edc1a51631071e5ef8b9912ca108c34341bf8d1e15f41be85c883332f440c8cbe729e22e2a0b9d4f1172a2f342be836f10c201a208bcbd517b2193c5cb40cd88a2033413140d3a06e045c1539321040a0354069830f1e7505c61a180d682db06ac34a404b84ae012a0b1cf1323f63f220afc34111650546783831a829f12bc81b4123826e4722084c15129cd03ce0028694819b0a7406640d78c320e6a04bc7952916095c2a292ad01e6025c9ad8450819b1ecca00407f8f2a0ac41b4825928d60cfca6f81710a6a043403f88928137035c1a081d1208e0cb412c831b013607fc95f40cb83f20aa205fc2b1068235b417993b88097012c09986a101ea032ca06404b84ae413c1ce80cd00960da41508101094d028633685870ade066408180fd0352028495440a7821a1034091807f220a54b2024c04925e90176103905e80930d3c9514035a4fe3024a768c2280531d14676400586ca00a40248b91017e004c5a1836d014e00142d48035250a017201ac02900922e44053859f000a13b49898bb917022eec1bb88b5006a2dba05fc365014e00a40248b91000a0684588859106f62bfc2d880e711521f8c6b58b43041e053c8438b810592239c5b740a780522ef40148bbb0092126c5c840758af24312024c04900522edc00285a900ea2ef40d5801316862eec93b859100bb0174588407580522ee402485a90356068c5888211113a01d40ee85b280eb163c014932525be2ec202fc69b113d01260d1800503da00a45de80290356004c37180050516163c4a58b11177616645a14029814e00a400285a900be012402e405f800a00a476c80a7031a01d402f80bf02122f841ac9072821300a400281a300be029c76c8075017e031408385770b52357c2e98b9916fa227c43f869303ca064205fc577152a163c2d888a90fc6068c05f8a8280bf00a40028ed9014e017a03ac00500523b640538577090e04240d180751abe2e341bb8d6b15623f1a03ac577173e2df41c1807482133b6402fc01300be2d4205fc1fb1501029e0d08028813f0ddc236405d8b42483c32e919f0dbe041c41b816d02e6144c284850f094210cc21a802b07e2017443c931680bb0f1404f8665084901262d0845b0ebe1d6436784ed123607b490788c3020e144c1a3847b18fa1bf42198435133a00cc05390a103b609340248610805300a405f8b0d00ba004c53b8b0527ce2c7202ec10900ba00a458c80bf161a001458d92c3160a0db40df865d233e12245858741161e0ddc197872c80bb04240148005163602fc58684ed16160cbc1bb8b1d00ba4cfc34c8b04821300a405f8b1f163a126c58640e18b1e0e442d840bf805202fc0098a77160a2c740628108817f00a458e8029000a02fc0f68b1901c22c140318903110606fc2d940e1800a4b0c05fc029163e163c0d58013160a097c58e402981c216a40d8816301c200a42bb85910b62228c3ef87f7113e40a443f882d002600140de81950cba080405f81c704be4a7c5498975171603140f8815f02ba09c422284430226547421480470f9d071e2c885b111461f7c44f902900262d3c59e929f21a207c459087130e3e056c1a28217168902fe0ca85770b2216c445187df0fee227c416821b04be4a7c549897517162de406281f102be05741b882710226547405f81c70f9d086e5a78635167508065f19277169903860b181ab04020382109cb4d1dc22cea070c5770b2216c445487e3113e40a407081bd024a01a45a7420180524b0c0024163800a00a42c881ed09da080400981628403) (ReplayFast.packedGroup 6 0x16a4056813b17cd02b60218be31e9e2e2a018c02d06f202b42d481e30b1a00c4037c5791f7100c62d481e30b1a0e2c0378d91006204ee46187c910f500c609d80311b5901be1c585a9008640dc5f388c307461f243d99429217e47ac995806e815b0e2c03dc5a90ece0572016c37900f602c4009802d06ca42e45f18015015900b61c585a90f4a1f0c2c4870b028a50240a585431b2206a4016856f0ed636945f1407b8b52059c0f1838b0f4a1f0c43d8379008642e45f18b4f00f62e2a0b3c38b0b521e943e1815d800a16a4216847d001636fc0bb41478ea6412204ac0632072025209dc36f040504be42f888308fa061c2d9412d86da2d3a08bd3bd1151042679f82c705963dc498d8fd880ef0dc41c2807680e71f2403940f986e61e3c1b0407784a21a443c780f9058201dc93040f98f1e4bac1618fdb04dd03ae19f82b1221e19ac94d862d081903a61cc8f6681bb120c00440cb836e06e442640c38e420dcc45740c18ea62e2205bc4a30981027e34c92d727c62402042c71f09464b72026cb4d0e8a2d1a00acbe30e8a2f42004c0150916002200ac009009a0214a3e8009002a01340428bd9176a15f407c8a8d00062dcc12b8b1727c22f6c0ef8bd6810b00540d18bb517b215f45b0801500122c5c0428a8d00062dcca838bdb0ab2202c814889717ad02162478008809b00240268009002a02145da81a316922f6458b848f151a2f5c39092d911f2541c5ed94ad049e546a042cb61002a2ed45eb8bd9010a2dcc00182fa810b2d2439092d9120220bc38d82fa809b2dcc001848f151900565cb8bb500122f5c2478a8d00062dcc00a8bd90afa116439093e7162e17945a4804b170900565cb8bd700122ed42478a8d00062dcc19a836b16c20de41c68859205235445ec400f8e824a5a004c009001e2f545da8bd90d1e013400a86ad16924b5c480882f03560e645468003018a2dcc78a82711f4206141638f3e802b003c5ec8bb517aa002400a8a8d00062dcca5488f9010a2f6c0d18b1729de24345b040858012003c5da8bd5002a2a345ec868f00062dcca5489010f2a220447c90230afa068c58b8085017a03740c48445084e155405b85a316c215c412b81cf0dbe04ec11f4085801e00240d18b17009a0e645da8bd5002a2a345ec868f00062dcca5489010fbe2f5c94f8b310e421fdc47f883f11f2408c1b9878f0afa027c0608b61010a245c9f58b850d660ca45e540c197b21c841b98257039e051c30582ab03861a9c16886d50656531c5c2409f83064a7c811895d209e0a145b0824f01da13241c2884d2a3a04440c780c3018204b443e408585e20cac156881b05a2070c4a9404d801e031c546801583560022007c1af0013003c0268b9d17b200240748bdf091a2a4c5dd8be3002a2d3c0ca836d018a049440e885910ba2d9c41687f70fbe1b7c139810f253e093c07380cb166900562468a9317be0dec2cd801516ce03b404286950b2a4fac312880f06a620e414a86b30f7212149e0408581da0dec5f1879506521d8c359808508d602641ca836b166a0c9c5bc82b11126489c6b681ff1249021642b885d20461f7c0c786e902b6192c29f8bac802b1e5412b903f0dbe467c32e8b79062e1a541b582a90b2a09a2004cbdf173a12340748a9317762e2c1bb8009169e06541b680c51ad6207442b885910ba2d9c420882d0fee1b7c8cf8273021e1d045f1824f06be039c19782a903d626ca004cb8b06ee2eec5498975010a2d9c0768be3065e0e543fc8aef0d06215c42c885d017a030c06080090aa6408c41a87df031e095432286bb02ba00543eb87db0e860abc38187150e2e2f1c81b8b78810b160c5c58377039e04bc42086df233e15a43a08be3065e0e54a1b885d01ce04143fb810f017a062c18d92ee809b003c0268085176a045c48287e30fa64e9c5b04085801e0134246836f010a2a1c04f8bb901d62d6c3e9837910ae2164811902925062ec40b380ed27d6063c5d9815b0ec61312075c085013e2ee45db879501d62d0c0b3837b024a43142a888590af62dbc41686c1176103ae0b3865d1766165469080e727f9027e0428bb7150e059c1b78b8106ee0e4c42c902910ae2104811818d267a2ecc04f8b5b0c4a152c116871317724a0c45a8bb1059e2dba04fd02917020ddc2cd836f0f2a1b7c8cf8bb9065e4a0c5d8857f0a76027c0e78b430d2215443ce8b6f0e260b3a04fc741286e0c0c4a240858f2a021454780eb170e2f740ed93e7169615f41b7837b08b22dd4158903d16c6189411688c90b2a1c4c04f8bc281d7076c5ee83770afa0dbc19791f31806150442b8bc30e261c848118b75267a027e1678bcc810b0dbc97a89050fc61f4c042809f021203ac0d28b06821307949f381a5160903ae12b836f25ea24143f19067072a1acca638daf0241027e0d2809f161502161bd846c809b003c5cb81ad17322e44347857d150603ac59f804d034a2c345cd808516ae03b42648755017a1acc194869527d6202c81494a90f362db438f903717250216347879504ae073c87182b716da52a448087df253e2ca404285f1036903ae5c88a830d1e15f43d280c506ea4b5c9828305121223448158901173619dc321864d0c961b0c3fb88cd021e044c3f68061225d013644d8b7d17322a0c347857d009a2d5c26480bd131e04fc5cd80eb16da)) (q (ReplayFast.packedGroup 6 0x55481b81a1012a03944118257210e0744150828303ea0bb2072c2bf000e009c273803500c621ac05b81550b0e039423e800b080a1ccc1e340e5804e139c2d485de80c74f6405f4035806a0afc003920f004e139c15f8007034602dc0aa80430696025406a8a1322be0a8403182a4817b2f8c5ee8af1177102de04f80270167139c456409f8b52068c3e4409d86c60ac4091409b8f2a1efa04ac363026d018e995811a806b0afc083800680531254014402783420afc0038695000a0bdc0a281a7011a0e7a00ec5231761001e00e806300f60084013803503560cfc158809516362c740038b1e812b027c81184b127d62a5201ac01d2a0e009c00e806300f6008401a40859a524f145dc4035835600d2028c1bd176d00d604e833f056200d46d7903702aa035402880b323ee07440728085113a227c811902927d62a3c0b98a92806b0cfc158858d09ce364404d889d113e408c4438035070a4fac0c98a91152608ac544815b016e043409f8704806b2c6c58e808501dd009e00e81ab004201ec0318027013e408c80f8095006a2c7a030cb8929e22f92013c02703560072013c01d2a0e0084031807b017a04b404e889d20460254700812d09660d942c68b1916362c2c53b8b1d162216c429487490d1e2bc40c0802702261fec44f835111ae2114030951d10fe1a2c322886d088504b604d889d2046025458d8b1d01df2c4c15a8b10817b018c03d8021010a0254811809f913a02762c6928d0b6215e45f1409b825216342738d910b5e15e45e34095a67a179c54040858b1a2c6458d8b1d0a5215e493b85b3160a227ca04870b110e0214589407f8f2a168c8cc401d80420a7c00e407596fa53c45cf40458aee01ba00ec06300f60084022801d0b52053c03a809517be01fc5e1409586f2139c04a852320da135404e8a8909062ec204ac3dd178e15d409483c901de22a454981610fc62e2c1ca809b166a0ce45f1407586f216340a58b1d16260dbc458401d97322c345ce8169150615e41c284e70b52053c5c983a9025236e400e88a102c22e7c3ee8b7d01362ca45cd83a30e3e193469c404580c601ec0108095070a16342d4813b025a01d40229037017a04f45a58bb7013e2f7a09ec365027a2d3c3bb8bba825b16342ba85230a9e0f740964075978e2f0c03a8b4482772e6459f9277173902565868b051632025458e40ad970253c45de4063815a05b40c4813b00f6057400284f7000a004c2c881950af211f40b783c90b5e227c8148a7b00c6205c579871f15f50656002847d02de364c1e48a92831300840ae8188805b2c1458e8b13005a2c7a0c4c13b00262c1400284f7163a2c646148140815b0624056848f0d2906260028481015905de2bc85751b55052e2bc8575186d02b6010807b029602b42c881770276120c5d98b95179e4f1445487e3072a02641978b2f01362e0a0bbc0ad02762e542d48bcd02ee011481b8bb3017a1ddc5a341779b220e142c88bbf0aea153c1b68b46815b04ec58a407f86de15e4291873e80f72d4c010807b035601fc58380ad01e62d943dd81ca815b120403fc0ad01e62c1c5b28b6316b616349e285770f76227444f8b69204640a499e8b5516ce05dc347863900fd02b65b28189002602c4a04870b015a16340b1813f0b5e227c4438b67016e2d720c4cb07030f16440bbcb63167249dc5b341638af215d4678407b8042052c241800516ae2d7c5838b6516b6163403d93c50aee22a407787e302c2058c04c8b5501362c8a0b1c1251671052e010938c80f7139c0568b648043068c010402d86ea01ea010c021005a2d5a003c5290e8a001a010c021005a068c5b640218342008209dc483000903362b580cc8273132c5a0402183460082081c47d175903f623e8028819b16141de84e2805316a40bb4021805200b401080130d2a230c2d480cd17362e4494688a30fbe2e643e48b9d217e1acc48b40cd8b4e1e5421685890e1650241d1857102964bc2010c8c30b52062434a8187004203345418b3f17322e440218daf018a1a4c2a18162819b061c5418b3f17322e6c5c88b7d018a4a34349837f0e921fec44e81d507b2039c4208351051a47240ad8308804316a40c48021008604ea010c5a7085a1e542c48571028a008407e8103019900862d391c9004204e4a9494790da61b641318539074506262d387950b52001417b8145085a16240dd85710a1e0e8a0c3c529173500a60d0802880f7163c2e64029805a068c5ce8b9f0af22e6c03d80290d2905ce0318a7a82d749fc5be416788fa2ea205cc523179100a62948028815b14a45af407381724a32037d2a30b1e14a4997403184b2471a016c1a1005a2d4c016806f0062230c03980b10b1a02b41b785cd16c62d74578940916b502b63d280ac80e700c41c585a911861f2485f86d9074601ec29c887b23da40da018c03101622da4294837d0e8a23b481689270aea5024678403180e600c45b44073993a15e4039403186fa0db4018857916cd01ce64e80e1193d01be5b2802d805a0de403780b100e6059c45487e30fa62de2039d0b91a6101be0168b7707161ce4235885f110616a403781670d2a164c0ae807282cf1634294871916f10576240800480df2de45bd857901c100c61c585a9072601ec42f81e3110634a2016c031005a0de4058858d00de02b605880130716) (q (ReplayFast.packedGroup 6 0x2060708081002a164424780d701a22d6c5b78bb701cb0dac0bf40d1802a03842bb80e50d1a03445ba40e58aee03842c8877b00f503860d580e4817f00145e680e1017d039600a800503422c545868b091f9e2c6a070c63517a1036e5ad8b630c6a2d9a06bcb9116ae1a345cc40d596be2d9c0e08b6481a70de404b40d186d64a12067c005162903360028b94818315ec16940ad9a8a02b2011c017004502fe0028bb2817305bc33f408186f6020205bc4e5001102d61b28008800f0afc003403181a200c2057c5970b3102b61b185b6813f228c45087df0fba1ba445b87868133164493b88250b31025e2c6852910c90246200812881030e241c28ce080c3242c405889f00c216ba01ac7910a4e00d2031d023203e01862208caa80ab04247d04051a4fe0e5c473404d812244d2011c0230dbe06d4216931880872f7c5a78b3517762f8c34980630b5500d602d8697009900a62948028805708340da82a480530e040b082090a9a36e2013c5a709e64e5a00ac015057e001c00f802704ae02d2013c01f002a0afc0038257004e16a4028802901b6025c00283650bba053c3078685006a01540158199267e0dbc3d088f91206408c80f88830b6a16bc8ef93bb00e900d60028b15161a30c40214029802a0afc003801f258601442d487c9002a009c01480050bba01840a78034805301442d487c9002a007ca04802880c300140288015057e001c00f825717662f3c5ca93c511521f8c04c8503165d01460d5801e80872c7c23c8b0a803f0afc0038015004e16a400f81e90361007e01385a90362005415f800702920d149708015057e001c0a480b100261dac02183991fc5005600f8653002900b60028982802b020400280270bba00b407880150a522ee412f8be2802b014400a8081000a009c15f8007162a03cc5e98095015a23e2028c02d004e01442948061163501460408365000a009c58a80f3179e2f4c5e881ab01c200aa016c081000a009c2ee8015057e001c2d4805106ca16bc44e889f203e40a4053802d0362025404f80ad177a4b5c5a840ada03e408ca5686ab0536034a04fcbe31e4a2f9a04acbb317a24b5c5a340518102001401385dd06ca16bc44e889f204640a405380a91eb64cf40288bd2802b007c3298081000a009c00f86e3057e001c1458d910029014600280510aee16bc816889d0086407c4478bce810b2c542938b0e80eb02e45e9404d830616bc44e9023113e0e24555902d139632ac0eb86750c3e1d2c277880923f202bc215402d857e001c158833f005a15e45f3930f086100b619f82b1057e001c2c885af113a227c7fb902917ce2d4440b871322010056831802d0bba060c2d78075113e1e441c49029155640b430f8015009a0dd402d879f03ae1a242f988508103120400f407597ca2f9c5a88853179100b60168b1a80d302542c68365163a2d3c5ce836d06f642da028c005015a2eca015c0751729007e013801f06ca02542c68085113e22a481487e3014e00ac09d8051024a2d3c0348b428057007c1b28027012a021444f9029113a408c053933d01520ac42c6833f096202cc00f8365004e0254042889f2052227481180a7267a02a419f82b11116163400282bf000e16a46d780d704ba0354075802b0a861c143a0811906364b3c0ad93b30102410c212809f174502a65c08b3d25ae2e2a053c1c9162102560028b1517662f345a385d917a102162c6808480c707bc451405586f60e045be402b8562029a00fc48300560afc003908d0b52009c0d8802b023a007c0aa806300aa177404a869480ab14842c284a505ba3b6c054867100aa3662031c02b0b52009c0d884bd003e13dc34a876b08fa151c031402b803e16a401382bf000e06c404d839900561efa04ac0f123ce14a493b8be2805740dc06781450b461b7c5a084a9005608fc44480d4803f0afc00380b7211a02dc01382bf000e16a40d88399028a025405f82b1288236bc0fc827f02be097400f8704817f16a40138589016e06c41cc82bf000e02fc2d1842d233e01fc4348f9b026a1c1205fc1450b1202dc3ca82bf000e167c21686df017e50eca3c40958b52009c0a281b1073202dc15f8007012a0ac46d7952d04ba0b6c0a840958b52009c0a2858903620e6405b8795057e001c2d1842d0dbe50eca3c80bf01fe04140be8f9b012902fe2ce842d123102de07e85a90f7d02ce5a88bbd04be2f9a02acfd500aa3bb204fcfab1df102760b58b9e80c7010c80a403589ce1dac0218062804f00d4247802680c716a42a18d912029010e87a80c117c9009e04e802700c6139c2d4804310f5018e01a8063013a0afc00382b3004e139c05980b7206d027604f8035057e001c2d481a3020e43ec871825d017e02743e1409f80c600d401384e7057e001c04f82b3206e068405bc823241d027e01a8027057e001c0d1809f020e139c10c8f890b4e1b3c22d91c9287e0a9c9998f1d10d614d411783b4813f068c01a82bf000e0d2c04f80fb0202067418d8f8908b6309c9ef409f806a0afc0038f89013b169c367845b1e66472204acd5702c9018e2408035857e001c08382bf000e027c01a802709ce16a40d08063016e161c81b8155012a1e542d390bf272e472404e81cf0daa1b6ca1488230eda0cec39880cc812b0afc003920f016e009c27382bf000e00d4031876b1e56) (ReplayFast.packedGroup 6 0x120400780c28123001c08340858d2a011627b8004804f2a440228a86803b008c0138481000a1a5400e809f00f50076002801d0d29009e0118481000a1a540038a8914fe0244549401d816e160400e83c88047008c58c8085012e02540134085804e008c0548b0709ce0bac48788830b6611f404240a9804601ca04bc02300e62c1c0a581d880e7003c58f4027801e008c58f8b070d1a2c42011c09700e6009c01180a90d2a13dc2c8838902c616242d8889d20ee1acc30680e7085a16740e9817b2632002c21b84f91cba0d6c0c5922b257102a604b87bb00e62d9204fcb5d01222d9a04bc06900e7008c01385e700e653bc04b8177204622742d984f723cd025e412802680ff36fc34a4073804e179c811889d0046209403f8073012b13dc34a40738aea01ca03fc00f251a2f92039c00f1791009e53e80271526047c0864027801e2a52011c023004e2d6c0028695001e0332034c00f16d1009e2c0802729de2eda013c581001e2ef2011ca7d001e2a54547868d150d003e00a806901de003c013802102ae01cc011800f004e0084034800516de29fc9f38659167501ce0078b7880db133c28c4069802a003c5ba80e1004601a4007806d00e6055c021406d80da01a2039cb3b14fe0d645b740238046003c5b6406981c2003c010807280a701a45c8402781c201ca007c0e1001e01fc1b98579057e008c00980b10b1a07040488b9b178a01cc01380bd0cb216c408b80d4804f169c3368023173616a4385814d088e2d9401381cf062a014a03fc00f00fe2d9c961800f17c6008c5ce833515ee02c203fc00f00462e740708be306f23b8442f888306d602c430b80d3175a11f405a400f81c2003c011807300fe2e6c5488b4d27ce2ee404a815716c902560118b9b27ce2ee42bc8379218a12045ee407f801e4c1c48287e300fe0cd41ca407f801e4c1c0e08695000a23e403983730f1e0afc01185a9167e055c27b847d0b2601fc08a8549068e0924737407380464e32007c09f0342027c0118b9d17c60cd41ca885910be40a4441800f16ce055c00280b51a520252007c023173a2f8c19a8b4f072a2164814836b06f2003c00280b5012e0252007c023173a2f8c19a839510b61f742d480730d2a13dc23e83a3178e05bc007407380462e740398be2813f2d3c58e8be300462e740cd8857204604140118b9d0b5208742f38bbb16ce423424087c880ff2d5c0788b7c80470384011405d82361b6c02e402381fe008c036c013233e1b7c82f80ad039d008e0d180232a0e010e00a8b7916762dd445c8b088047068c0114029a04605c2011c0430162163401180b52a0e16c445187df0fee227481180fd01b600a41b981c1017900a62c680ff0f2a2c745f1802917160ee40b880e7166a4a7c82c810e808703fc01180b52a0e001434a858d0b62227c81480a7113a408c99e80a902e203ac06d8587023a41b4021402381fe04642c495070f2a03ac34a81230046017c2c880ce80bf15e493b85b100be2d32011c7952a0e16240758695024603fc58e8591013e049444e902302e22e2c1c0919f0dbe008c03f939d00d904962c887950b624734831409f97c62d3c2cf8589057e541c07d8b3520ca193433895130c0251a48318bc70b6214bc392809e82472f7c58c8bdd06e616442e691cd178503ae07f95070b1a036c08e8b1d17c600a494680eb113a408c0b88121969e0afc074c0fb166a1e8c0e2833701d104762c692770239036e06d8bde823b07045a6411b84ae24bc827411984ae1e549fe919f0dbe417c42481fd19f645b207fc1a301fd04262c68bdf074e2f7207fc0ff0356004c084811381aa01ea084c0ff0356004c34a858d000e541c3ca8109021a044c0b48b09012218d41b98b1316222cac2c3870b01c61a142d1842d0cf9044e0d58013020e1a52086c57902f22a3a084c0ff0356004c34a8b1d15264fac4129023016a2274081c6170205041e07e8a7e820b03845494101a60e1c843c640ff8346541c3ca80cf01fe061a067c01516362c2458e8b05163207040a080cf02da473461440ff8356005407f810102d229fa080c59103560dcc080816915e22a4407e8a870b9a05b48e68a8882032f7454793070fca179a07fcbe31526179c4129023016a418c44e84f708fa1e4c2d940fd95260704548401f803e29fa07dd11324da062a079c58d0a4e16b2078c25124f100a658e802917c503be240801081d72e240e08b8a81c3120c00840db83822f72068cbe703822f92061c0b516de2ef45dd80c3177100460d58010819b15dc5b4865b16c9004600a801117222db40708591091e2e64034c6351739004600a80e1000a036c5b8801116d600a45bb401180d2033406d801516f22dbc070859106de2bc45ba86cf000a2dc405a837b01a214a4994801101ce4c8409040db86d602d4070837b01d6025c06d8bb881d700145e8851d179d036e1b580b501c20dec04b80d181c22f8c06886131699034603492c3019b03842c880cd016a005403d8b7906de111a066c48f01c2164406d859106d602d4223406981c200540348bbd173e03445bd406981c20e240348b91019a035e2bb806f173501a600a800500d22dbc5d984bb1771020624d8b7880d3123c04080e1031a035c24d806881af17ac07040d186d61852040c0e1002a16440408bbd16d22e7c5bd8577077d)))) (q (q (ReplayFast.packedGroup 6 0x1de0028d9a80eb001429b4073800a354a037c005178101b60028da680d300146224063800a2e5a030c0051945017e0028b7280b700146964053800a2f2a028c0051709012e0028bda809300145ea4045800a2f62021c00517ad00d60028ba680670014659402f800a32ea016c005166100ae0028a8c804f001467c4023800a36da010c76300d9007e3cb8799006500260028008803b060c03b401586560302009c0050749004609f801080070014001401189461494064400f885a45d2003c0390a91001600e8015000a2de4003849b16d9001e00e8005002a001c009800f16de1e2c59d8b79126a1b8c14580af0089003e0098007002a00145bc801d0b1e174c12f889d1676095c01094ad16d6012c584400580260074003801f001e008c2bc80050f16163c2d88d5f11521b2459e4005803a003c011857906d6007c00986e30022042c003828b000a1a54028893b1702174c0cb8cbd113e1d3c3a590290f3e02443d04023801e007400f8b8b0022042c0288695000a1204009400f804615e4009801d0b1e004408585b1006a227480f80230af2007c00986e3003a001c145800f24fe02740d18b0b0712016a011cb9d003e068c58e8007171600740108b4f06e2210c5f14021803a0e0c00980110216001c058878b0ea602d4824401f803a007c01080230af200ba011c01d06fa2d3c6b5885f1106004400e85d31776163c085802d0b61008600f801d0022008401381a30af2163c2d8889f20524c1c5a6896d0045009e0108579003a163c2d8889f20524c1c5cd402381322c6a010c01f003a0054008810b000e2e745a78be300421a5400281a30b122c7498780e880432f8c00e87bb03cd007e003801f002700742c780110216004c010802b004601440588049017d008e24d8b8a804300742c780530276010c0108bdf00a62d2c4b2801d0b1e04ec003828b015e008a010c053003a163c02f801d0026004401080070b1e014c09d810b169e2e2c1b880270d2a068c58e84f720c60182013c01d0026163c029813b001e009a010c58f004202fa029c013003a0054008810b0162018c0298b7916d615e41c1814680c7004408580b1002600745cc8b8729e2008a029c011021602c400e858f000e0084071805306e6415c59540538022042c058800f173a009e0c881e68043163c05a85b1113a407c93f8b8b0c6a2e02009c01d0026008401580270093005400e837d00c6217c441858f0022042c3bd849b005b418c27b81030d2900ae00a8080804f16a4010838b0022042c0d8801d06fa163c3bd80a120c5008600e858f004204ec0218011003a163c010813b004e2f7c4b28b4b0af202640114027803a163c010813b0026162400785a90f7e017c5f1872302410086009800704ae04cc38580e30502182c0008057081200aa009c01d0b1e005405a85b1113e40a403480b5003a163c008810b0b62227c814889d203e001434a8015004e042401080530026068c053402796f22dd45b7804916ed00862d4800f0f7e004408580050d2a02d400e858f0212014c01087230346009c58d8b1d005a0402034c02f16f22dd43278b6e8087068c02140639ad6084a030c2fd216101160d18b08804f2ccc3dd8b028047068c58c4013800e0e243dd806117722d3498785770d2603145998013105a0eca010c0070f7617ac5dc401d801e011400e8023001e2f9c2bc8021163e0054008810b000e009c058869516a2036476c82c4804f003c0138022808b003c0108b1f008a41c2013c015004e2dea022c00f0022042c002801516f61a54013cfcf17c9008e0079073004300442c88021001e00545bd8be706e6042c0688be50d2a173427b8bc880431644007801516f600440858007000a2ef434a85770b622274811933d171a2f9c059863517c2007e2b486d104ae04cc82f8207041603d4141401d89022f82008c0e1001e005454a8a91003e2a4c083858f06e62a2c2e680451511001e00e8007034600445ab849b16cd00760348011800e068c01380070046042c008858f0042007434a84f700c60dac0bf846b10be220c23e8481178642d45d44063972612042ba81d91731007601380070022163c010801d06d605fc235885f1106185c2408166803b12045cc847d05d62e3c00e890e804f001c01080110046042c0028695070e163c03084bb004e15dc5dc406181ae2e42013c3bf1735008e00381a3000e06840138023006b057434a402780220e1c07080230902009a011c0110b1e001c0108a8301ca2a3a008c007004201841b980350022008c0d08579001e11ac42f888309ee11f434a80f3175d01860078be68023003c00380210022001434a858d177a15dc1df9070806b00d40038021001e008c1b5812f08d500d60078011000a1a542c688cb000e0084011836b06f2003c03a854e804706340079072800f0384003401d9106185a003c007160e018c0118007003a00d4030848116224c145824063800e2c72030c38701622c742bc806f163500d60038072803b001c53b40138b220182003c01d0046001c009808500f61644371806900c610e42498b670af20dcc5ac80351671018e1c4807b124e2d6c5b3805b0ba5004e00980070225016e1b987910b22060c44e889f203e018c06590290f5a1eac02d879f0e9e1d2c048c6750e520a1a003c01d010a001c01180910b02) (ReplayFast.packedGroup 6 0x16740588041054e3b4c023c28d004d0106044823722c644da01cc4e7008e3b1c03280411dd212d4026823700710136773804d1d890106891860105c608dc020873b0e0e1462032cee71d8a0224153804f9da60a345b240479dce3b1425b80471d960224026c2a71da60a346774047896e011c095807511221ff40a140419da63b1482e86f31dce0a9c146802719de125c0618ce6807f00bc2ff862f0df219a2017c04101b6035476e802f0df218f49af844f0cda0132017c04101b6035476e9247006e0034772828901b6035476e92471d8609ac30188711dce1884017905d0cd219c47758631042a13a4769803f00e2162a020c0411dbd00be245802e808300d47d48603006e010437c86690baa4e02020c0351f52491c14482df1f8a17040174037801a06cc01b804f042a090411b806700da036c01a8fc300823e1c7d486010c4e491c4388fc51e223efc37e92430baa4e047de82df0bee00fc33a806510261d0c3e5406d81ca3b4c76f8eeb0d521dd476e8eed1dd2180c92388710dfa490c7618ee70baa01b49c08ee480db18a403881b30bee00fc33a8813115602ac3a191b280cf038400680bb00ce3b4c76f8ee500e218a406a8edd248e3b0c2c5803e80cf18b406d80351f523d5c650404f8ce23ff401c80db0ba23f12020cfc10eea3f0a01bc0370ce245a47fe8039006a17447db40398ba23bb201bc62f001a08541208237006e3b4c01c8edd008e17f42348ec5008219a42ff86011dca3ba402784671dcd013e0d9862300d619d440f88270e2e4822020c2410dfa3bb201cd165248e11a443886f91d863b147738ee5007e40d40354037846e085401a8039006e01047c24037842a08dc01c80350c5e003402084690dfa3ca433485ff009e3c3c2338036809f18bc37e92431f661dd47da80e501c2013c00480b9177e11242858490809f1194004800b0192120c34a40418dfa459201cc035001a3edc7c79165248e11a443886f91e323cdc01bc0370fd21f9c40a88ab007e01ac7eb400d801a3db401c8ecf007a034c06d80351ede3dac7b4862f01e6328201ec47d001100e6004847d001a3db401c8f6b01b23dbc06a8f69083612040068f6d00723dac06c8f6f1ef200f40598f66807b00347b680391ed603647b780d51ed2180c82e8f770836013c11c8f630c5201c417a803d22b207dc10a80830c921cf4791403d801a3db401c8f6b01b23dbc06a8f690c0641747bb84e90836013c11c8f630c52031a01cc0a500f200347b685e300720fa401e8f6f081e3da40208481239a3de492180b31eea3d9c25a878300d90106093803d1ede03cc250403d80f2119c7b9800d1eda039c7b4804f26ae3dc43728049091e028a01cc4671ee601e40068f6d0b9618bc7b780e71ed2013c9ab83cd1ee21b94024849901450036006841f1d9e101c7b584111ed203f47b78041007a03d4006841f1d9e03f47b784111ed2101c7b580390006042c2f7861b09b212cc0338877117a03bc3718543012a02f404c84170361019e00684111ed2107c76780fd1ede101c1728f6a807b03f47b7800d083e3b3c2088f69080e3dac0338039007a186c04987e90fce420486784d901d612cc2738a088083186c9b840399ef2003407e8f6f0b7600e432680490926002201cc5bb00850096241802a801b003407e8025048e4a942de802c804b03f47b7800d1d9e03a47b480dd1ed6178c85d84ff089a0022006c0ff1ece00347b182352471003607e8f6f246a00347a485071ed6035c2788f68801b04040068f6908323dd49ab923509ce03fc7b380fd0bc614ec26684c3004a3ddc2808571024e00e42308099237a1bfa012c0fd1ede187417f87730e021d5c474882724720854012400da46a03f47b780ff1ece178c06b8f6b224a01e42338f7723120bfc7848101096614ec7bc8041239a0032020c0410bde03140688049004a1bec40f8f71210210fc1dd400d80e601dc194843f1ee21bec00683430f8d040607a854881ff16f419380fd1ede178c00481011ed2035c7b580ff079e42ea080c5bd064e03f4027923101ff0ebc122802c81fb107400485bd0bc615248e6854681eb16fc7bc40bd817a469c7b340f38dfa3de2078c1c50109024e1f5809281df0fac32b40eb87d60f6a01ac3fb006903a61fe803481cf0fe401a408f811e00d2072c53100690386295803481bb0fdc01a40db87ea00d206cc3f30069035e1f7803481ab0fb401a40d387fe00d2068c6510069031632580348043167c01040b388420312035c06b0165033e03580b31042231c14686230cea1b0a02ac2bf00a9033600e80488197025401540c988924222063c07126a1031612085d081870ec401ac0a5006903061328691286102fe1cc8f9e80c3173c229405b80b60182011c02f0d22008a05ec05f005a0cdc02140b7a61e012a05ac04300be0124931808480b7016c3488b748167188c8da40b18afe487a056c4810011026600484f708fa068c0568099068e018c2a480b91f3902660d180af0f5205d427b854904da120404c40af800a00aa056c005014d02a625284ad02b1029e001802a814b11fc0044063800a018c021802b066a0286001805e800b001406e409f800a029204ec0050ee10266002849c801b00140064097800a07ca04ac005018d02460028b16810b00145a44081800a2d8203dc0051b79)) (q (ReplayFast.packedGroup 5 0x258a000c00500ae0004054800e800b0d0c20b8243000a18c40fc801f239a24da003c00b035e068c0018045001202442c4802b073202b4024802f031600a40038031001a02a4010809e801b00242c4818b0006017c00d815300ae01bc07b9505258e093c12b88f9010203b42ab400780be068c0488009008a021400e8081011a00cc02b800d0032001ca2080248067021402f80a9099e0084a1a802503c20062017c00300be00240c280e301be115c042869100a900ae0d78034801700242c481af0006068c27b847d00160114048805100be01bc007878f03060e041b982ad258e24ac91f88f88053021c78640238ce2001482e4017801a001e01680f100bd001600380050cc6005c05280ca802f123404b4007800e02940314007800a005c7d340058b82001433186650942016433180050cca128401580070c0a17fc300802908aa1614001809d1fb23f3401186c501ca00ca014c663000a19942508007002e181430185ff0c0210b422e8131085a11740c282ef013a0bbc0068fd91f461c3c02d4007800a198c33280070a8d008e011807a802f029400b8663073200a200bc663002e1f24014c095015d005e24685bd0c0a09043318665002e00a4009802a805317047e8402786e61e3c148825105f223e2012c025261e00b2008c005014a010c01380530012029c02f801100de1204014401180121c2c00880448053029401580950136010c053805f00a6009c004870b08fa011404f80e10e42168c21684c702723f32013c009090602b40528053034600ac04880a7008a010c02f829700a2165404280270d2202d4148809f005e00b447c8029010100d60568094805f060c1c2825127d603e44054027814a0122012c00908fe012a00cc1c50019005e01b802f007e11a401290bb08ce0a9c00b8ec5009e3b9a00bc035002e119c3178ae3217611a42e886fd2486085433491651f6617a47948fb11f5e3e147a88675051a033c00c87a500c23ed200bc03508ce11a485d82a7215e005c026848b0902009c2018f291f620a347c24025805e11a401f862f006e00341f2845f08ce00e401a802508ce00d41f2859d0082011c23482a7096600ec273804d091e122c240802b013201dc013808f00d201d4076807b11223cc434c94aa808f11a4153862f0dfa490c8b2844b1e523ec40238f84804b00ec23384690c5e06cc01285d10dfa490c10a82370cd245947d982a71f0a17a47948fb11f5e188c146806b0cea33bc40f88150fb21c740e6402588d20092026d1651f6d0096012847f01163eda012cfb7248e022c3d880248073167402680391dba180c04584810cd101367738ec51ba2) (q (ReplayFast.packedGroup 3 0x5402840038092021400980110132024402180a1057e000c076804524c61c840668027005a03041a180508007012400480130022010c05080950102027c32e919f00a211f4011832b018a02fa000c0110216032c3df839900020ca43598003010203b4002872b03d60a4c41d87e1022100161c280ed02b63b340c740038216199c06540018022000427b8008800306bc000803d0a910006003800b035e042c0d18003008a0024048800101c61c2c24080cb07320034002805d016e257a002c4f7126d00060048589035e000c003800b010e042c00080fb002d00062c481a30e460d0c000887503160d6c06f807d261a) (ReplayFast.packedGroup 1 0xa5015e02b40018013002202640488009085a139c021809501360284085807f0e1601140378001027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34690 : (runProg 6 (evenMask 217) (s34690,get4 s34690 0) p34690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h95 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R Z7753 u64 64),(R u1 Z3 1)⟩,⟨Z971,Z4498,Z971,Z971⟩,⟨(R u104 Z1845 104),Z5207,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2550 113),(R (R Z6185 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3675,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4739 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5375,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u113 Z2726 113),Z6544,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨Z1382,(R Z4903 u126 126),Z1382,Z1382⟩,⟨Z2221,(R Z5586 u126 126),Z2221,Z2221⟩,⟨(R u49 Z2895 49),(R Z6868 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4120 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R Z5772 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,(R Z7566 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z4564,Z999,Z999⟩,⟨(R u104 Z1863 104),Z5253,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2587 49),Z6268,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3760,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1195 u88 88) u95 95),Z4777,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u104 Z2082 104),Z5432,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2773,Z6640,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z390 80),(R Z4040 u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1409 u95 95),(R (R Z4937 u12 12) u76 76),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2242,Z5620,Z2242,Z2242⟩,⟨Z2959,(R (R Z7056 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4244 u124 124),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5012 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R Z5841 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3182 u64 64),(R (R Z7638 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z4660,Z1035,Z1035⟩,⟨(R Z1945 u40 40),Z5302,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2628,Z6412,Z2628,Z2628⟩⟩,⟨⟨Z251,Z3813,Z251,Z251⟩,⟨Z1309,Z4813,Z1309,Z1309⟩,⟨Z2159,(R Z5504 u126 126),Z2159,Z2159⟩,⟨(R Z2810 u39 39),(R Z6712 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4078 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1441,(R (R Z4956 u12 12) u76 76),Z1441,Z1441⟩,⟨(R Z2290 u76 76),Z5668,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2999,(R (R Z7235 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4332,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R (R Z5037 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5868 u126 126),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7657 u24 24) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),(R Z4704 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5331,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2664,(R (R Z6480 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z292,Z3852,Z292,Z292⟩,⟨Z1348,(R Z4857 u126 126),Z1348,Z1348⟩,⟨Z2186,Z5541,Z2186,Z2186⟩,⟨Z2835,(R (R Z6822 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨Z531,(R (R Z4103 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1483 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z5724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,(R Z7396 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z930,(R Z4416 u126 126),Z930,Z930⟩,⟨Z1799,(R (R Z5053 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6020,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R Z7795 u64 64),(R u1 Z8 1)⟩,⟨Z982,Z4512,Z982,Z982⟩,⟨(R u104 Z1850 104),Z5223,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2554 113),Z6200,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z147,Z3710,Z147,Z147⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4744 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5380 u126 126),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2743,Z6560,Z2743,Z2743⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨Z1386,(R (R Z4924 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2225,Z5593,Z2225,Z2225⟩,⟨(R u113 Z2928 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4204,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5782,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3075 u64 64),(R (R Z7571 u24 24) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z4580 u124 124),Z1009,Z1009⟩,⟨(R u45 Z1880 45),(R Z5266 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3764,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1200 u95 95),Z4783,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z2116 109),Z5449,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2782 u126 126),Z6656,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z406,(R (R Z4055 u12 12) u76 76),Z406,Z406⟩,⟨Z1414,(R (R Z4941 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2248,Z5643,Z2248,Z2248⟩,⟨Z2964,(R (R Z7108 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z813 80),Z4256,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5017 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R Z5845 u126 126),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R (R Z7643 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,(R Z4668 u126 126),Z1039,Z1039⟩,⟨(R u104 Z1954 104),Z5306,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2644,Z6432,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z275 78),Z3823,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1322,(R Z4823 u124 124),Z1322,Z1322⟩,⟨Z2171,Z5516,Z2171,Z2171⟩,⟨(R u103 Z2819 103),Z6766,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4084 u12 12) u76 76),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4961 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5694,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3009,(R (R Z7308 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z905,Z4350,Z905,Z905⟩,⟨Z1759,(R (R Z5041 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z5964,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7668 u24 24) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,(R Z4716 u126 126),Z1113,Z1113⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5337 u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2675 u124 124),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z302,Z3857,Z302,Z302⟩,⟨(R Z1355 u94 94),(R Z4866 u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2197,(R Z5557 u126 126),Z2197,Z2197⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6826 u24 24) u88 88),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4107 u12 12) u76 76),Z538,Z538⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R Z4978 u12 12) u76 76),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,⟨(R u109 Z2320 109),Z5742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),(R (R Z7502 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z934,Z4444,Z934,Z934⟩,⟨Z1815,Z5193,Z1815,Z1815⟩,⟨Z2522,Z6040,Z2522,Z2522⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7830,(R u1 Z15 1)⟩,⟨Z986,Z4531,Z986,Z986⟩,⟨(R u104 Z1855 104),Z5230,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2558 113),Z6228,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3726,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1170 u24 24),(R (R (R Z4748 u12 12) u76 76) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z2067 104),(R Z5401 u126 126),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2749,Z6580,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3886,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1395,(R (R Z4928 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2234,Z5604,Z2234,Z2234⟩,⟨Z2942,(R (R Z6973 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4212,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5003 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),Z5797,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7585,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z5292,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z6360,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z4798,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5476,Z2133,Z2133⟩,⟨(R Z2786 u126 126),(R Z6672 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4064 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z4947 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2256,(R (R Z5650 u124 124) u126 126),Z2256,Z2256⟩,⟨Z2982,(R (R Z7113 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4280,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1723,(R (R Z5022 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5855 u126 126),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3243,(R (R Z7648 u24 24) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4680,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1963 104),Z5314,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2648,(R Z6448 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z283,Z3827,Z283,Z283⟩,⟨Z1329,Z4831,Z1329,Z1329⟩,⟨Z2176,Z5527,Z2176,Z2176⟩,⟨(R u103 Z2823 103),(R Z6805 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4088 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1469 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),Z5698,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3017,(R (R Z7333 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z920,(R Z4362 u126 126),Z920,Z920⟩,⟨Z1763,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),(R Z4728 u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2015 103),Z5342,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2679 u124 124),Z6508,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3863,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1360,(R Z4874 u126 126),Z1360,Z1360⟩,⟨Z2209,(R Z5570 u126 126),Z2209,Z2209⟩,⟨Z2871,Z6839,Z2871,Z2871⟩⟩,⟨⟨Z555,(R (R (R Z4111 u12 12) u76 76) u124 124),Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5748 u126 126),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3051,(R (R Z7507 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z958,(R Z4460 u124 124),Z958,Z958⟩,⟨Z1822,Z5197,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7842 u64 64),(R u65 Z20 65)⟩,⟨Z992,(R Z4548 u126 126),Z992,Z992⟩,⟨Z1859,(R Z5244 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2577 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3737,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1186,Z4770,Z1186,Z1186⟩,⟨(R u104 Z2072 104),(R Z5416 u124 124),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2754,Z6596,Z2754,Z2754⟩⟩,⟨⟨(R u104 Z383 104),Z4016,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1402,(R (R Z4933 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2238,Z5610,Z2238,Z2238⟩,⟨Z2952,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z755 80),Z4231,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1651 80),(R (R Z5008 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2409 109),Z5807,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7633 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z4616 u126 126),Z1025,Z1025⟩,⟨Z1924,Z5297,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6396,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z4804,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z5499,Z2152,Z2152⟩,⟨Z2792,Z6696,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4071 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1431,(R (R Z4952 u12 12) u76 76),Z1431,Z1431⟩,⟨(R Z2266 u12 12),Z5658,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7215 u24 24) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4308 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1736,Z1736⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z5864 u126 126),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3261 u95 95),(R (R Z7653 u24 24) u88 88),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,Z5326,Z1968,Z1968⟩,⟨Z2652,(R (R Z6468 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z288 78),Z3835,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1341,(R Z4846 u124 124),Z1341,Z1341⟩,⟨Z2182,Z5535,Z2182,Z2182⟩,⟨(R u103 Z2830 103),(R Z6817 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4098 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),(R Z5714 u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3037,(R (R Z7338 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z924,Z4396,Z924,Z924⟩,⟨(R Z1788 u39 39),(R (R (R Z5049 u12 12) u76 76) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z6004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R (R Z7679 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z4735 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z5351,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3873,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1374,(R Z4896 u126 126),Z1374,Z1374⟩,⟨Z2217,(R Z5578 u124 124),Z2217,Z2217⟩,⟨(R u104 Z2878 104),Z6849,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4115 u12 12) u76 76) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z5756,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3060,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3060,Z3060⟩⟩,⟨⟨Z967,Z4476,Z967,Z967⟩,⟨Z1832,Z5203,Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z6152,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3397,Z7734,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R Z7762 u64 64),(R u1 Z4 1)⟩,⟨Z972,(R Z4504 u124 124),Z972,Z972⟩,⟨Z1847,Z5211,Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4740 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5376,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z344 103),Z3878,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1383,(R (R Z4921 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2222,Z5587,Z2222,Z2222⟩,⟨Z2916,(R Z6873 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4192,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5776 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3068,(R (R Z7567 u24 24) u88 88),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4568,Z1003,Z1003⟩,⟨Z1864,(R Z5255 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6272,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3761,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1196 u88 88) u95 95),Z4780,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u45 Z2084 45),Z5438,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z6644,Z2776,Z2776⟩⟩,⟨⟨(R u104 Z392 104),(R Z4044 u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1411 u95 95),(R (R Z4938 u12 12) u76 76),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨Z2961,(R (R Z7083 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4246 u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5014 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5842,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3183,(R (R Z7640 u24 24) u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R Z4662 u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1947 u40 40),Z5303,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2633,Z6416,Z2633,Z2633⟩⟩,⟨⟨Z260,Z3818,Z260,Z260⟩,⟨Z1311,Z4814,Z1311,Z1311⟩,⟨Z2164,Z5505,Z2164,Z2164⟩,⟨(R Z2813 u39 39),(R (R Z6719 u24 24) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4079 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1444,(R (R Z4957 u12 12) u76 76),Z1444,Z1444⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5669 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3003,(R Z7277 u64 64),Z3003,Z3003⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨Z1753,(R (R Z5038 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2490 49),(R Z5871 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7658 u24 24) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,Z4708,Z1091,Z1091⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5333,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2667,(R (R Z6484 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z293 78),Z3854,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1349,Z4859,Z1349,Z1349⟩,⟨Z2187,(R Z5548 u124 124),Z2187,Z2187⟩,⟨Z2840,(R (R Z6823 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4104 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z5735 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,(R (R Z7489 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z931,Z4428,Z931,Z931⟩,⟨(R u103 Z1808 103),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7820,(R u1 Z9 1)⟩,⟨Z983,Z4516,Z983,Z983⟩,⟨(R u104 Z1851 104),Z5224,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2555 113),Z6208,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z148,Z3716,Z148,Z148⟩,⟨Z1148,(R (R Z4745 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5381,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2745,Z6564,Z2745,Z2745⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1388,(R (R Z4925 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2229,Z5598,Z2229,Z2229⟩,⟨(R u113 Z2933 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4206,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1606,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1606,Z1606⟩,⟨Z2382,(R Z5783 u124 124),Z2382,Z2382⟩,⟨(R Z3077 u64 64),(R (R Z7572 u24 24) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),(R Z4584 u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1894 u39 39),Z5267,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2602 113),Z6288,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3765,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1254,Z4787,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5459,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,Z6660,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4056 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1417,(R (R Z4942 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2250,(R Z5644 u124 124),Z2250,Z2250⟩,⟨Z2965,(R (R Z7109 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4266,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5848 u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z7645 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),Z4672,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1957,(R Z5308 u126 126),Z1957,Z1957⟩,⟨Z2645,Z6436,Z2645,Z2645⟩⟩,⟨⟨Z276,Z3824,Z276,Z276⟩,⟨Z1323,(R Z4824 u126 126),Z1323,Z1323⟩,⟨Z2172,Z5521,Z2172,Z2172⟩,⟨Z2820,(R (R Z6767 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4085 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z4962 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),(R Z5695 u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,(R (R Z7320 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z906,Z4352,Z906,Z906⟩,⟨Z1760,(R (R Z5042 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R Z7669 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5338 u126 126),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2676 u124 124),Z6496,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z305,Z3859,Z305,Z305⟩,⟨(R Z1356 u94 94),Z4869,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2198,Z5558,Z2198,Z2198⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6827 u24 24) u88 88),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4108 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z5743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u124 124),(R (R Z7503 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z936,Z4447,Z936,Z936⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7717 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R Z7831 u64 64),(R u1 Z16 1)⟩,⟨Z988,Z4534,Z988,Z988⟩,⟨(R u104 Z1856 104),Z5240,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2574,(R Z6232 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z164,Z3729,Z164,Z164⟩,⟨(R Z1171 u24 24),(R (R (R Z4749 u12 12) u76 76) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z2068 104),Z5408,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z3974 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1396,(R (R Z4930 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2235,(R Z5605 u124 124),Z2235,Z2235⟩,⟨Z2946,(R (R Z6975 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4216,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5005 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R Z5800 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7587 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z4605,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5294,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z4799,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5489,Z2136,Z2136⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4068 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1424,Z1424⟩,⟨Z2259,Z5653,Z2259,Z2259⟩,⟨Z2992,(R (R Z7115 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4294,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,(R (R Z5023 u12 12) u76 76),Z1733,Z1733⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5858 u126 126),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3254,(R (R Z7649 u24 24) u88 88),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),(R Z4683 u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 Z1964 104),Z5320,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2649,(R (R Z6452 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z284 78),Z3829,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1330,Z4834,Z1330,Z1330⟩,⟨Z2177,(R Z5529 u124 124),Z2177,Z2177⟩,⟨(R u103 Z2827 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4094 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1470 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),(R Z5699 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,(R (R Z7334 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z921,(R Z4364 u126 126),Z921,Z921⟩,⟨Z1765,(R (R Z5046 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z5988,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,(R (R Z7676 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R Z4730 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2016 103),Z5343,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2680 u124 124),Z6512,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z329,Z3864,Z329,Z329⟩,⟨Z1368,Z4885,Z1368,Z1368⟩,⟨Z2210,Z5571,Z2210,Z2210⟩,⟨(R u104 Z2872 104),Z6841,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z556,(R (R (R Z4112 u12 12) u76 76) u124 124),Z556,Z556⟩,⟨(R u29 Z1507 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R (R Z5750 u124 124) u126 126),Z2329,Z2329⟩,⟨Z3054,(R (R Z7508 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z959,(R Z4462 u126 126),Z959,Z959⟩,⟨Z1826,Z5198,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6092,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3392,Z7730,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4552,Z993,Z993⟩,⟨Z1860,Z5246,Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z6252,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z1187,Z4771,Z1187,Z1187⟩,⟨(R u104 Z2073 104),Z5426,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2757,(R Z6600 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z384 80),Z4024,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1406,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1406,Z1406⟩,⟨Z2239,Z5611,Z2239,Z2239⟩,⟨Z2953,Z6987,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z757 80),Z4234,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z5009 u12 12) u76 76) u124 124),(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2411 109),(R Z5808 u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3179 u64 64),(R (R Z7634 u24 24) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨Z1930,Z5299,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z6400 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3797,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),Z4809,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2153,(R Z5500 u124 124),Z2153,Z2153⟩,⟨Z2794,(R Z6700 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4073 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1435,(R (R Z4953 u12 12) u76 76),Z1435,Z1435⟩,⟨Z2269,(R Z5661 u126 126),Z2269,Z2269⟩,⟨(R Z2996 u124 124),(R (R Z7227 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4310,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1737,Z1737⟩,⟨(R u104 Z2478 104),Z5865,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R Z3263 u95 95),(R (R Z7654 u24 24) u88 88),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z4696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,Z5327,Z1969,Z1969⟩,⟨Z2653,(R (R Z6472 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z289,Z3843,Z289,Z289⟩,⟨Z1342,(R Z4847 u126 126),Z1342,Z1342⟩,⟨Z2183,Z5537,Z2183,Z2183⟩,⟨Z2831,(R (R Z6818 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R Z4099 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1475 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,(R (R Z7340 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z925,Z4399,Z925,Z925⟩,⟨Z1789,(R (R Z5050 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R (R Z7680 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R Z4736 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u103 Z2029 103),Z5353,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2713 113),Z6528,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨Z1375,(R Z4898 u124 124),Z1375,Z1375⟩,⟨Z2218,(R Z5579 u126 126),Z2218,Z2218⟩,⟨(R u104 Z2880 104),Z6850,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),(R Z5758 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,(R Z7521 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z968,Z4478,Z968,Z968⟩,⟨Z1833,Z5204,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6172,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3399,Z7735,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z7776,(R u1 Z5 1)⟩,⟨Z979,(R Z4506 u126 126),Z979,Z979⟩,⟨Z1848,Z5216,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6192,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z139,Z3679,Z139,Z139⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4741 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5377,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),Z3879,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,(R (R Z4922 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2223,Z5588,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R Z6882 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4196,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1567 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z5779,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3072,(R (R Z7568 u24 24) u88 88),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4576,Z1004,Z1004⟩,⟨Z1868,(R Z5256 u126 126),Z1868,Z1868⟩,⟨(R u49 Z2589 49),Z6276,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z190,Z3762,Z190,Z190⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z4781 u124 124),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u109 Z2110 109),(R Z5441 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6648,Z2779,Z2779⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4048,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R Z1412 u95 95),(R (R Z4939 u12 12) u76 76),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2245,Z5638,Z2245,Z2245⟩,⟨Z2962,(R (R Z7095 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4248 u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5843,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3211,(R (R Z7641 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R Z4664 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5304 u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2639,Z6424,Z2639,Z2639⟩⟩,⟨⟨Z263,Z3820,Z263,Z263⟩,⟨Z1316,Z4817,Z1316,Z1316⟩,⟨Z2165,(R Z5508 u126 126),Z2165,Z2165⟩,⟨(R u103 Z2816 103),(R (R Z6736 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4080 u12 12) u76 76),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1450,(R (R Z4959 u12 12) u76 76),Z1450,Z1450⟩,⟨(R (R Z2292 u76 76) u124 124),Z5671,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3005,(R Z7286 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨Z1754,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2497 49),Z5956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3314 u126 126),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z4711 u124 124),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5335,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2670,(R (R Z6488 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨Z1353,Z4861,Z1353,Z1353⟩,⟨Z2188,Z5554,Z2188,Z2188⟩,⟨Z2841,(R (R Z6824 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4105 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R Z5736 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R Z7500 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z932,Z4432,Z932,Z932⟩,⟨(R u103 Z1809 103),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),(R Z6028 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,Z7824,(R u1 Z10 1)⟩,⟨Z984,Z4520,Z984,Z984⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z154,Z3719,Z154,Z154⟩,⟨Z1167,(R (R Z4746 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5388 u126 126),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2746,(R Z6568 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z354,Z3883,Z354,Z354⟩,⟨Z1389,(R (R Z4926 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2230,Z5599,Z2230,Z2230⟩,⟨(R u113 Z2934 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5001 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2383 45),(R (R Z5786 u124 124) u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3078 u64 64),(R (R Z7575 u24 24) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),Z4588,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5274 u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2603 113),(R Z6292 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z4794,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2784 u126 126),Z6664,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4058 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1418,(R (R Z4945 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2253,(R Z5645 u126 126),Z2253,Z2253⟩,⟨Z2967,(R (R Z7111 u24 24) u88 88),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4273,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5852 u126 126),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3235 u64 64),(R (R Z7646 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),Z4675,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1961 104),(R Z5311 u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2646,Z6440,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z281 78),Z3825,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,Z4825,Z1327,Z1327⟩,⟨Z2173,Z5522,Z2173,Z2173⟩,⟨(R u103 Z2821 103),Z6770,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4086 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z4963 u12 12) u76 76) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),(R Z5696 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3012,Z7323,Z3012,Z3012⟩⟩,⟨⟨Z907,Z4356,Z907,Z907⟩,⟨Z1761,(R (R Z5043 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z5976,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R (R Z7670 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z4722 u124 124) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5339,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2677,Z6500,Z2677,Z2677⟩⟩,⟨⟨Z308,Z3860,Z308,Z308⟩,⟨(R Z1358 u94 94),Z4872,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2199,Z5567,Z2199,Z2199⟩,⟨Z2867,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z551,(R (R (R Z4109 u12 12) u76 76) u124 124),Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z5745 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3049 u124 124),(R (R Z7505 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z941,Z4448,Z941,Z941⟩,⟨Z1820,Z5195,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7722 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7832 u64 64),(R u1 Z18 1)⟩,⟨Z989,Z4536,Z989,Z989⟩,⟨(R u104 Z1857 104),Z5242,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2575,Z6240,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u12 12),Z3733,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z4750 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z2069 104),(R Z5409 u124 124),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2751,Z6588,Z2751,Z2751⟩⟩,⟨⟨Z380,Z3984,Z380,Z380⟩,⟨Z1400,(R (R Z4931 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2236,(R Z5606 u126 126),Z2236,Z2236⟩,⟨Z2949,(R (R Z6977 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5006 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z5801,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5295 u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2613 113),Z6376,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z5494,Z2150,Z2150⟩,⟨Z2789,(R Z6688 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4069 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1426,Z1426⟩,⟨Z2263,Z5654,Z2263,Z2263⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7116 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4296,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z5024 u12 12) u76 76),Z1734,Z1734⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z5860 u124 124) u126 126),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3259 u95 95),(R (R Z7650 u24 24) u88 88),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1057 29),(R Z4684 u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1965 104),Z5322,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2650,(R (R Z6456 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1335,(R Z4836 u126 126),Z1335,Z1335⟩,⟨Z2178,Z5531,Z2178,Z2178⟩,⟨Z2828,Z6807,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4095 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1471 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R Z5700 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3021,(R (R Z7336 u24 24) u88 88),Z3021,Z3021⟩⟩,⟨⟨Z922,Z4368,Z922,Z922⟩,⟨(R Z1786 u39 39),(R (R Z5047 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1120,(R Z4732 u126 126),Z1120,Z1120⟩,⟨(R u103 Z2019 103),Z5347,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),Z6516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3866,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1369,(R Z4887 u126 126),Z1369,Z1369⟩,⟨Z2211,(R Z5575 u126 126),Z2211,Z2211⟩,⟨(R u104 Z2874 104),Z6842,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z557,(R (R (R Z4113 u12 12) u76 76) u126 126),Z557,Z557⟩,⟨(R u29 Z1509 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z5751 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3055,(R (R Z7509 u24 24) u88 88),Z3055,Z3055⟩⟩,⟨⟨Z960,Z4468,Z960,Z960⟩,⟨Z1827,Z5199,Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,(R Z7731 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z4556,Z997,Z997⟩,⟨(R u104 Z1861 104),Z5248,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z177,Z3758,Z177,Z177⟩,⟨Z1190,Z4772,Z1190,Z1190⟩,⟨(R u104 Z2074 104),(R Z5429 u126 126),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2764,Z6632,Z2764,Z2764⟩⟩,⟨⟨(R u104 Z386 104),Z4028,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1407 u95 95),(R (R (R Z4935 u12 12) u76 76) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2240,(R Z5614 u124 124),Z2240,Z2240⟩,⟨Z2956,(R (R Z7041 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u80 Z759 80),Z4236,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1659,Z1659⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5809 u126 126),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7636 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨Z1942,(R Z5300 u124 124),Z1942,Z1942⟩,⟨(R u113 Z2617 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1304,(R Z4810 u124 124),Z1304,Z1304⟩,⟨Z2156,(R Z5501 u126 126),Z2156,Z2156⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4074 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1437 u12 12),(R (R Z4954 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2270,Z5662,Z2270,Z2270⟩,⟨(R Z2997 u126 126),(R (R Z7231 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R (R Z5028 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z5866 u124 124) u126 126),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3299,(R (R Z7655 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,⟨(R u93 Z1082 93),(R Z4700 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z5328,Z1975,Z1975⟩,⟨Z2654,(R (R Z6473 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z290 78),Z3849,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1343,Z4850,Z1343,Z1343⟩,⟨Z2184,(R Z5539 u124 124),Z2184,Z2184⟩,⟨(R u103 Z2832 103),(R (R Z6819 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z524,(R (R Z4101 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1476 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z5720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z926,Z4404,Z926,Z926⟩,⟨(R Z1791 u39 39),(R (R (R Z5051 u12 12) u76 76) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z6012,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R (R Z4737 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5358,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u113 Z2714 113),(R Z6532 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3875,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1376,(R Z4899 u126 126),Z1376,Z1376⟩,⟨Z2219,Z5580,Z2219,Z2219⟩,⟨(R u104 Z2883 104),(R Z6855 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4118 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z5769,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3062,(R Z7556 u64 64),Z3062,Z3062⟩⟩,⟨⟨Z969,Z4486,Z969,Z969⟩,⟨Z1834,(R Z5205 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2532 49),Z6180,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,(R Z7740 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R Z7781 u64 64),(R u1 Z6 1)⟩,⟨Z980,(R Z4508 u126 126),Z980,Z980⟩,⟨(R u104 Z1849 104),Z5217,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2553 113),Z6196,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z1146 u94 94),(R (R Z4742 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5379 u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2742,Z6556,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z346 103),Z3880,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,(R (R Z4923 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2224,Z5592,Z2224,Z2224⟩,⟨(R u113 Z2927 113),Z6927,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4202,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5780 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3073 u64 64),(R (R Z7569 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z4578 u124 124),Z1005,Z1005⟩,⟨Z1871,Z5259,Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6280,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3763,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z4782 u126 126),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2115 109),Z5443,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2781 u126 126),(R Z6652 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4054 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1413,(R (R Z4940 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2247,(R Z5640 u124 124),Z2247,Z2247⟩,⟨Z2963,(R (R Z7107 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u80 Z811 80),Z4252,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5016 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),(R Z5844 u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z4666 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1950 u40 40),(R Z5305 u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2642,Z6428,Z2642,Z2642⟩⟩,⟨⟨(R Z272 u14 14),Z3821,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1321,Z4820,Z1321,Z1321⟩,⟨Z2166,Z5510,Z2166,Z2166⟩,⟨Z2817,(R (R Z6752 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4082 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4960 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5693,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3006,(R Z7291 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z900,Z4347,Z900,Z900⟩,⟨Z1755,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z5960,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3315 u124 124),(R (R Z7667 u24 24) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,(R Z4712 u124 124),Z1101,Z1101⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5336,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2673,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨(R Z1354 u94 94),(R Z4865 u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2189,(R Z5556 u124 124),Z2189,Z2189⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6825 u24 24) u88 88),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4106 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z5740 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3046 u124 124),(R (R Z7501 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z933,Z4442,Z933,Z933⟩,⟨(R u103 Z1810 103),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,Z7715,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R Z7826 u64 64),(R u1 Z11 1)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨Z1854,Z5229,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6224,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z3722,Z160,Z160⟩,⟨(R Z1169 u24 24),(R (R Z4747 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5397,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2748,Z6576,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3885,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1394,(R (R Z4927 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2231,Z5601,Z2231,Z2231⟩,⟨(R u113 Z2939 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4210,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5002 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R Z5787 u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4602,Z1017,Z1017⟩,⟨(R u109 Z1905 109),(R Z5283 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1267 29),(R Z4796 u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),(R Z5470 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2785 u126 126),Z6668,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4062 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1420,(R (R Z4946 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2254,Z5646,Z2254,Z2254⟩,⟨Z2970,(R (R Z7112 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4276,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1712,(R (R Z5020 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),Z5853,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3242,(R (R Z7647 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z4679,Z1042,Z1042⟩,⟨(R u104 Z1962 104),(R Z5312 u126 126),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2647,Z6444,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z282 78),Z3826,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1328,Z4826,Z1328,Z1328⟩,⟨Z2175,Z5526,Z2175,Z2175⟩,⟨Z2822,(R (R Z6794 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z495,(R (R Z4087 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z5697,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3016,(R (R Z7332 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z908,(R Z4360 u124 124),Z908,Z908⟩,⟨Z1762,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z5980,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R (R Z7671 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z4724 u124 124) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5340,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2678 u124 124),Z6505,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3861,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1359 u94 94),(R Z4873 u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2205,(R Z5569 u124 124),Z2205,Z2205⟩,⟨Z2868,(R Z6838 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z554,(R (R (R Z4110 u12 12) u76 76) u124 124),Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R Z5747 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),(R (R Z7506 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z954,(R Z4458 u124 124),Z954,Z954⟩,⟨Z1821,Z5196,Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6076,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7841 u64 64),(R u65 Z19 65)⟩,⟨Z991,(R Z4544 u124 124),Z991,Z991⟩,⟨Z1858,Z5243,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6244,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3735,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1173 u24 24),Z4768,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2070 104),Z5411,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2752,Z6592,Z2752,Z2752⟩⟩,⟨⟨(R u80 Z381 80),Z3996,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1401,(R (R Z4932 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2237,Z5607,Z2237,Z2237⟩,⟨Z2950,(R (R Z6979 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z750,Z4228,Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5007 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2398 45),(R Z5805 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,(R Z4612 u124 124),Z1024,Z1024⟩,⟨(R u109 Z1917 109),(R Z5296 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),Z6392,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z4803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R Z5497 u126 126),Z2151,Z2151⟩,⟨Z2791,Z6692,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4070 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R (R Z4951 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2265 u12 12),Z5656,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4302 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5025 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u104 Z2469 104),(R Z5863 u124 124),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3260 u95 95),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4688 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1966 104),(R Z5324 u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2651,(R (R Z6460 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z287 78),Z3831,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1337,Z4842,Z1337,Z1337⟩,⟨Z2180,Z5532,Z2180,Z2180⟩,⟨(R u103 Z2829 103),Z6809,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z505,(R (R Z4096 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1473 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z5701,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,(R (R Z7337 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z923,Z4388,Z923,Z923⟩,⟨(R Z1787 u39 39),(R (R (R Z5048 u12 12) u76 76) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R (R Z7678 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R (R Z4734 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2021 103),(R Z5350 u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2694 49),Z6520,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3868,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1370,(R Z4892 u126 126),Z1370,Z1370⟩,⟨Z2212,Z5577,Z2212,Z2212⟩,⟨Z2877,(R Z6847 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z558,(R (R (R Z4114 u12 12) u76 76) u126 126),Z558,Z558⟩,⟨(R u29 Z1554 29),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z5752 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,(R (R Z7510 u24 24) u88 88),Z3056,Z3056⟩⟩,⟨⟨Z962,Z4472,Z962,Z962⟩,⟨Z1828,Z5201,Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6148,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R Z7732 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z4562,Z998,Z998⟩,⟨(R u104 Z1862 104),Z5249,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z183,Z3759,Z183,Z183⟩,⟨Z1193,Z4773,Z1193,Z1193⟩,⟨(R u104 Z2075 104),Z5430,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2770,Z6636,Z2770,Z2770⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4036,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R Z1408 u95 95),(R (R Z4936 u12 12) u76 76),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2241,Z5616,Z2241,Z2241⟩,⟨Z2958,Z7055,Z2958,Z2958⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z4240,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5011 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R Z5840 u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),(R (R Z7637 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨Z1943,(R Z5301 u126 126),Z1943,Z1943⟩,⟨Z2626,Z6408,Z2626,Z2626⟩⟩,⟨⟨Z250,Z3811,Z250,Z250⟩,⟨Z1307,(R Z4811 u126 126),Z1307,Z1307⟩,⟨Z2157,Z5502,Z2157,Z2157⟩,⟨(R Z2808 u39 39),(R Z6708 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z459,(R (R Z4075 u12 12) u76 76),Z459,Z459⟩,⟨Z1440,(R (R Z4955 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2273,Z5666,Z2273,Z2273⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7233 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R (R Z5036 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u80 Z2480 80),(R Z5867 u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7656 u24 24) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z4702 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5330,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2661,(R (R Z6476 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z291 78),Z3850,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1347,Z4853,Z1347,Z1347⟩,⟨Z2185,(R Z5540 u126 126),Z2185,Z2185⟩,⟨(R u103 Z2833 103),(R (R Z6820 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z529,(R (R Z4102 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1477 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R Z5723 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,(R Z7369 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z927,(R Z4412 u124 124),Z927,Z927⟩,⟨(R u103 Z1796 103),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z4738 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5360 u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u113 Z2720 113),Z6536,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3876,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R (R Z4901 u124 124) u126 126),Z1380,Z1380⟩,⟨Z2220,(R Z5585 u124 124),Z2220,Z2220⟩,⟨(R Z2888 u88 88),Z6863,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4119 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R Z5771 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3066,(R Z7565 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z970,Z4492,Z970,Z970⟩,⟨Z1838,(R Z5206 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2549 113),Z6184,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z7748,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34690 ok34690)
