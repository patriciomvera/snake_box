import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s40288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 130851279847436) (lf 57349)) (node (lf 12685025421) (lf 963877534855512118) (lf 12685025421) (lf 12685025421)) (node (lf 7181295691) (lf 819750794927980590) (lf 7181295691) (lf 7181295691)) (node (lf 16443613413) (lf 9372081008709192351820) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899282953) (lf 3522875) (lf 127553416003606) (lf 4899282953)) (node (lf 8929043885775664726162) (lf 1144024264971190339) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 864790089736650804) (lf 1744981) (lf 1744981)) (node (lf 9150666052579047833768) (lf 1130484879725854732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838921751) (lf 3342697) (lf 127556503011396) (lf 5838921751)) (node (lf 2056381) (lf 1117015865977405536) (lf 2056381) (lf 2056381)) (node (lf 66526426882133) (lf 900819986267308086) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856946225) (lf 1130522265537675312) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100617059377319) (lf 1144006675268616232) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 7896161332227578953792) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618513076) (lf 7969660047360073564168) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1597579) (lf 1148555360443678942) (lf 1071971070053826574) (lf 1597579)) (node (lf 61026184060943) (lf 918839888039215168) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 9298023799943902789678) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798631) (lf 1144050653250650190) (lf 7986798631) (lf 7986798631))) (node (node (lf 909820592747806859) (lf 3342663) (lf 8707836070477622345764) (lf 909820592747806859)) (node (lf 1098977826827436180) (lf 1135019264605519939) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 117112149942421) (lf 9371846808334429126708) (lf 117112149942421) (lf 117112149942421)) (node (lf 13429734148749317144652) (lf 1130522263255973902) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5972860937) (lf 3309941) (lf 130855172161606) (lf 5972860937)) (node (lf 16980123837) (lf 1135043453861691459) (lf 16980123837) (lf 16980123837)) (node (lf 8120901705) (lf 954863182198456374) (lf 8120901705) (lf 8120901705)) (node (lf 1085498367919587536) (lf 16845930564) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288670247) (lf 1116988373153112110) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575462789314) (lf 7896125290236420390952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843297) (lf 9372081002112122585152) (lf 1843297) (lf 1843297)) (node (lf 136905775538391) (lf 9002758780282980319240) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 107762072190996) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 1008913531800387648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1135002771931119662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454227529) (lf 9150593984532266614870) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288457229) (lf 3391829) (lf 127554489745446) (lf 3288457229)) (node (lf 1107989974220161190) (lf 139648916504654) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834291348) (lf 7896161325630509187124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980484301) (lf 1130533258775068692) (lf 16980484301) (lf 16980484301))) (node (node (lf 303139) (lf 3359103) (lf 16510484598) (lf 303139)) (node (lf 1564855) (lf 8264925063722461151272) (lf 1564855) (lf 1564855)) (node (lf 1117015867454554312) (lf 8855446061760190873654) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16309182643) (lf 2056400) (lf 16309182643) (lf 16309182643))) (node (node (lf 92919941079177) (lf 107214463942708) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460469257547055112) (lf 9298113868637915480104) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 942183) (lf 9150548940839411433544) (lf 942183) (lf 942183)) (node (lf 9372063017957968363702) (lf 1044949471886901256) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 90170020102166) (lf 4765048839)) (node (lf 12953460911) (lf 109956397858883) (lf 12953460911) (lf 12953460911)) (node (lf 131955422757064) (lf 9298276001523035996206) (lf 131955422757064) (lf 131955422757064)) (node (lf 136904835915945) (lf 1130480481410842632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3556941843) (lf 3375457) (lf 129754184122416) (lf 3556941843)) (node (lf 532533) (lf 1008923970718318659) (lf 532533) (lf 532533)) (node (lf 135804250415255) (lf 9298239976024551850036) (lf 135804250415255) (lf 135804250415255)) (node (lf 110620845065368920025317422) (lf 16845553686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99517145063557) (lf 900812289283219496) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 2056395) (lf 9150485886046581620800) (lf 2056395) (lf 2056395)) (node (lf 139104933028083) (lf 1130538762373087342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7181033515) (lf 1144013269854871604) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906181) (lf 9372080988917983051816) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 7896161338824648720460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905775554793) (lf 936831195260567564) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 82472901722126) (lf 77978150488493595035746308)) (node (lf 15906349221) (lf 1080963973643788342) (lf 15906349221) (lf 15906349221)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 1135023662652096590) (lf 16443547813) (lf 16443547813))) (node (node (lf 92368171745412) (lf 3473729) (lf 135249997512726) (lf 92368171745412)) (node (lf 7852171285) (lf 112163272900684) (lf 7852171285) (lf 7852171285)) (node (lf 48933972254741) (lf 8855301945472603127860) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906726091) (lf 972854493581082636) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 3260781) (lf 134153572876356) (lf 12282159239)) (node (lf 1466539) (lf 1144037461594194016) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 8855337975369133785142) (lf 6510288983) (lf 6510288983)) (node (lf 1657386792662138928) (lf 1130537658700693552) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100617059360903) (lf 819750800632234030) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 9371810772940340330536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338135) (lf 9298113881832055013440) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040562678857908) (lf 936831194992132104) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 127552879132686) (lf 1089541)) (node (lf 91277957880799342247591950) (lf 105558351306816) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 9150485876150976970798) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 9150548947436481200212) (lf 15638257863) (lf 15638257863))) (node (node (lf 630797) (lf 3457353) (lf 130852890460196) (lf 630797)) (node (lf 3691405351) (lf 116553870327875) (lf 3691405351) (lf 3691405351)) (node (lf 134704738771141) (lf 8265060178308352278580) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177963) (lf 1130537656418992142) (lf 16175177963) (lf 16175177963))) (node (node (lf 156136825323532) (lf 3277175) (lf 1071975472529522776) (lf 156136825323532)) (node (lf 1564735) (lf 1144050657881211000) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1116992771199713334) (lf 136903762043093) (lf 136903762043093)) (node (lf 1085498367650955440) (lf 1130533262130511942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7046766631) (lf 1144009973803499566) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 9298077839840896450600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 193520556818524) (lf 9150503904843137646664) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672183) (lf 96766150443016) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 1044949472692207636) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 1080971125838446656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339946054) (lf 9298113871936450363438) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528037642281) (lf 9298239994716249522262) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 149536802717708) (lf 3359063) (lf 107763951239216) (lf 149536802717708)) (node (lf 9076653868811560468630) (lf 963886881576763476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 9298113875234985246772) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826572574799) (lf 16845537300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1351843) (lf 3473791) (lf 134154915053656) (lf 1351843)) (node (lf 2089151) (lf 9371729708147047514152) (lf 2089151) (lf 2089151)) (node (lf 778315) (lf 9150666024534118629430) (lf 778315) (lf 778315)) (node (lf 66528306159669) (lf 1130537661385048152) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 128104447402121) (lf 963869287243235380) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 9150548923247225389096) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 9298167929425630068808) (lf 1990885) (lf 1990885)) (node (lf 9372058511608756486326) (lf 8560262102494514708488) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 936856484699471894) (lf 13355786375)) (node (lf 132504104607919) (lf 954873085252239432) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 132506789388457) (lf 1130494775062216712) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5704687637) (lf 3490145) (lf 7969885260326791331908) (lf 5704687637)) (node (lf 532521) (lf 1080981571400237142) (lf 532521) (lf 532521)) (node (lf 135804653068487) (lf 9372080995515052818484) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192058031) (lf 1130512369261789222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15369412773) (lf 954870334661230632) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 7822239234749645635624) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 7822338327135587500096) (lf 6510321741) (lf 6510321741)) (node (lf 139104664576181) (lf 16846340214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1925291) (lf 878307492667850806) (lf 1925291) (lf 1925291)) (node (lf 119311039013001) (lf 7527082325669036064814) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 9371900864724097204300) (lf 7047258181) (lf 7047258181)) (node (lf 136905708437736) (lf 936845488911941644) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 7305703364793423233038) (lf 1335429)) (node (lf 1062952877965000868) (lf 1116999922186387510) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 59929625468997) (lf 7379562416274619760686) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449944167) (lf 1117010363385823310) (lf 7449944167) (lf 7449944167))) (node (node (lf 109962438189190) (lf 3178821) (lf 8560081973902582349860) (lf 109962438189190)) (node (lf 134702322573477) (lf 963882476215304259) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 7527172400960118521908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15772246187) (lf 16845471756) (lf 15772246187) (lf 15772246187))) (node (node (lf 963870385950048390) (lf 3375473) (lf 1107999870830952518) (lf 963870385950048390)) (node (lf 1548349) (lf 1117024657037197379) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 918834384776822838) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192107185) (lf 138002669535300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8486285992611741450374) (lf 918829986596020270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834057990151) (lf 7896107275837910876200) (lf 47834057990151) (lf 47834057990151)) (node (lf 8523604055) (lf 9298122889031309770816) (lf 8523604055) (lf 8523604055)) (node (lf 69827109511223) (lf 7969732104954111623176) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7969669061156398088212) (lf 2483134469)) (node (lf 97318524477583) (lf 954868679756505152) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 8855355985369596788782) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 9298167936022699835476) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3457357) (lf 8707655927592038826022) (lf 1171471)) (node (lf 65424633159703) (lf 123151745400899) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9371864822732938641460) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057823949) (lf 1130494775867523092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237135) (lf 3219847) (lf 1099005866386817128) (lf 1237135)) (node (lf 4228309039) (lf 6641611585233067819048) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 8855392018564662329398) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852679251) (lf 13288562758) (lf 7852679251) (lf 7852679251))) (node (node (lf 2751766537) (lf 878307492533633076) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 1008898681950814248) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 1080973869248528456) (lf 15101321425) (lf 15101321425)) (node (lf 140204310421719) (lf 8560172030501967134728) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 13959856148) (lf 1543577607)) (node (lf 4362477615) (lf 1135012670153392192) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879339913230) (lf 9150548926545760272430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 108807456308923179341512744) (lf 9372081014206750490710) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3211609) (lf 972891880533196848) (lf 10134659219)) (node (lf 8120623157) (lf 1080980471888609364) (lf 8120623157) (lf 8120623157)) (node (lf 65426780905495) (lf 9150548929844295155764) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438324271) (lf 1130512368188047382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1351717) (lf 131954482479139) (lf 134156257230956) (lf 1351717)) (node (lf 12953559217) (lf 7527082322370501181480) (lf 12953559217) (lf 12953559217)) (node (lf 1810643) (lf 9372062982216054931510) (lf 1810643) (lf 1810643)) (node (lf 68727597867061) (lf 1130533264412213352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 128104984289417) (lf 1080962877555081268) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 9150593959243499175976) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 9372026963314640552008) (lf 1990887) (lf 1990887)) (node (lf 8121147509) (lf 129751499767816) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 972891878788366358) (lf 11208417415)) (node (lf 132504104607913) (lf 1080973869248479267) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839151123) (lf 7896026217641687826484) (lf 5839151123) (lf 5839151123)) (node (lf 136905372803273) (lf 138002669043720) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283269) (lf 3195235) (lf 972891881875374148) (lf 117110136283269)) (node (lf 499755) (lf 1135024762163740739) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 7822284278442500816950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144046262788374758) (lf 1130533259983028262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 30239724216359) (lf 1008913530189774888) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 9150404808059149271080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369941) (lf 9298077853035035983936) (lf 8389369941) (lf 8389369941)) (node (lf 136905641205973) (lf 7969624018563054534664) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11879669901) (lf 918834384642531382) (lf 11879669901) (lf 11879669901)) (node (lf 7969930299079227113608) (lf 8264952088618760306734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 9298122895628379537484) (lf 7315693605) (lf 7315693605)) (node (lf 136905574121688) (lf 936857583540027404) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529086) (lf 107761669537806) (lf 1335431)) (node (lf 1062952877964951692) (lf 1144014369366499382) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12249124496039062568972) (lf 7896071250339426730030) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986864231) (lf 1117024657037197390) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3342661) (lf 8707755005684329529380) (lf 9597722763)) (node (lf 134702322458773) (lf 1080976068271767619) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 8265042163909842763828) (lf 119311307530437) (lf 119311307530437)) (node (lf 68726792478797) (lf 1130500273023090702) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 188425) (lf 3539313) (lf 118760544075846) (lf 188425)) (node (lf 8389107765) (lf 1135039060579942512) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 8855355989767643299894) (lf 8120901717) (lf 8120901717)) (node (lf 132507057856721) (lf 1130534361507938372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26940786663461) (lf 954870335063883822) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 9298059825442386935848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843423) (lf 9298239982621621616704) (lf 1843423) (lf 1843423)) (node (lf 69826975162455) (lf 7231871349203642138632) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 936845489448812564) (lf 4630814725)) (node (lf 131403384971407) (lf 963875879145463872) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 954858784151945262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 9298276022413756923988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3457359) (lf 108862791794726) (lf 11745222795)) (node (lf 105015642742935) (lf 136347495546947) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 1080962874132250676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177933) (lf 138002669142036) (lf 16175177933) (lf 16175177933))) (node (node (lf 1826959) (lf 3441021) (lf 15839395948) (lf 1826959)) (node (lf 12953575599) (lf 7527055300772736909352) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905638600) (lf 8855401025763917086774) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443662547) (lf 138004548681836) (lf 16443662547) (lf 16443662547))) (node (node (lf 7046832169) (lf 918833285130903604) (lf 7046832169) (lf 7046832169)) (node (lf 57730333745221) (lf 7896161319033439420456) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101272273) (lf 8265096218100487585864) (lf 15101272273) (lf 15101272273)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 129752305074196) (lf 2617368583)) (node (lf 62126769446953) (lf 1144019866924638272) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 9298167915131978907694) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905372803303) (lf 9298276037806919712880) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3473755) (lf 8707836077074692112432) (lf 14161207443)) (node (lf 450601) (lf 1135023662652096579) (lf 450601) (lf 450601)) (node (lf 103367511432038389123694614) (lf 9150593965840568942644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 61029808201775) (lf 1130533258909286422) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10773348927598900822020) (lf 819747502097350696) (lf 135256305746036) (lf 10773348927598900822020)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 7822320312737077985344) (lf 1827019) (lf 1827019)) (node (lf 68727329169461) (lf 1130534364192292972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1044928033423917192) (lf 1116991671687995444) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 9298239969427482083368) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 963882476215320652) (lf 1925315) (lf 1925315)) (node (lf 66528306077785) (lf 78074720927756) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 73735) (lf 3522863) (lf 1107999867609726998) (lf 73735)) (node (lf 12148170899) (lf 1117002666804314179) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9297978767246163886132) (lf 14295916691) (lf 14295916691)) (node (lf 9150666052579048063176) (lf 1130534357481406472) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087049461892) (lf 3342691) (lf 13960249412) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 1080987066810892384) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144046262788341934) (lf 16845684774) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88859811120685952419553314) (lf 1116999921246863400) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 7527136365566029725736) (lf 125908377215173) (lf 125908377215173)) (node (lf 1024093) (lf 1080969471202017344) (lf 1024093) (lf 1024093)) (node (lf 139104664461493) (lf 8559928836122088685576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15906201741) (lf 954863182198366262) (lf 15906201741) (lf 15906201741)) (node (lf 8560262142083443753096) (lf 9371756733043346669614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 9298239989218691383372) (lf 15906709733) (lf 15906709733)) (node (lf 2072827) (lf 13959790604) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675216444) (lf 134149814779916) (lf 155653)) (node (lf 15906349233) (lf 1008906378532118582) (lf 15906349233) (lf 15906349233)) (node (lf 5302214667) (lf 7822239238048180518958) (lf 5302214667) (lf 5302214667)) (node (lf 15906676933) (lf 963886874261880910) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899282953) (lf 3350935) (lf 129752439291926) (lf 4899282953)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 7822284277342989189172) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150666052578913616040) (lf 675616918174089228) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282159251) (lf 3178861) (lf 9003074065242245660740) (lf 12282159251)) (node (lf 1564851) (lf 1135030262339436640) (lf 1564851) (lf 1564851)) (node (lf 5973401685) (lf 7822320307239519846454) (lf 5973401685) (lf 5973401685)) (node (lf 62129856913457) (lf 1130531061630828592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 127005338443943) (lf 1144006672785104936) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 8855301938875533361192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 8265096213702441074752) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618382004) (lf 81372987424776) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 13959806990) (lf 1335443)) (node (lf 61026049810471) (lf 918839882200670272) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 9371810776238875213870) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 1144052852273938510) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3375433) (lf 118758262374436) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1135019269370642508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 918833285265195060) (lf 134704470319253) (lf 134704470319253)) (node (lf 13429788191944845590604) (lf 1130531059349127182) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 729109) (lf 3342709) (lf 134153707094086) (lf 729109)) (node (lf 1548469) (lf 1135043458626453624) (lf 1548469) (lf 1548469)) (node (lf 103972048137830297584173128) (lf 963870381587415094) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1085498367919587504) (lf 138002669551686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26940786663433) (lf 1116999921649516590) (lf 26940786663433) (lf 26940786663433)) (node (lf 963880284776317062) (lf 8265060171711282511912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1585320401457348696) (lf 918844280381472840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775538359) (lf 91268592222216) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 936857584076898324) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1080969471201902627) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 7896161322331974303790) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500738633) (lf 9298167937122211463254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288457225) (lf 3424597) (lf 129753513033766) (lf 3288457225)) (node (lf 1107989974220161174) (lf 139646433083459) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1761367) (lf 8265096207105371308084) (lf 1761367) (lf 1761367)) (node (lf 9298240007368016167116) (lf 1130534358286712852) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 319523) (lf 3383707) (lf 127557845188696) (lf 319523)) (node (lf 17114325175) (lf 8855220874082240544808) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 9150593966940080570422) (lf 778333) (lf 778333)) (node (lf 9224480056519836713138) (lf 1130531064315183192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 128104447402149) (lf 954862082686615587) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098123534344) (lf 9371900844932887904296) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 106994141370981130044981282) (lf 9298122893429356281928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957968232630) (lf 1062963870396416008) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 7305658333195195957270) (lf 9597689991)) (node (lf 16174686383) (lf 109964249645128) (lf 16174686383) (lf 16174686383)) (node (lf 131956429430988) (lf 9372062977818008420398) (lf 131956429430988) (lf 131956429430988)) (node (lf 128108608430249) (lf 1130481580922486792) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 172037) (lf 3408225) (lf 130853695766576) (lf 172037)) (node (lf 8120705077) (lf 1008923977362178134) (lf 8120705077) (lf 8120705077)) (node (lf 135804116164807) (lf 9372026952319524274228) (lf 135804116164807) (lf 135804116164807)) (node (lf 140203907735787) (lf 16845668388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125906229469349) (lf 900827139132686376) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 7084369471799921393704) (lf 1663171) (lf 1663171)) (node (lf 1126021967398977738) (lf 9298059838636526469184) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905641320661) (lf 16846274670) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10994736874783047434250) (lf 1144021519816441908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119310502109321) (lf 6715425586424339398702) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 8855392030659290234956) (lf 1876069) (lf 1876069)) (node (lf 136905775554777) (lf 82472767504396) (lf 136905775554777) (lf 136905775554777))))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 90169483231246) (lf 1106053)) (node (lf 15906152589) (lf 1080971125167358006) (lf 15906152589) (lf 15906152589)) (node (lf 1053954476615417994) (lf 9150404811357684154414) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 1144030862041055310) (lf 15369543845) (lf 15369543845))) (node (node (lf 109960357789828) (lf 3506497) (lf 6494001601647080685604) (lf 109960357789828)) (node (lf 64324987297813) (lf 954875282128011340) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 9150449850652492824628) (lf 64327403610133) (lf 64327403610133)) (node (lf 15906726059) (lf 1130522263121756172) (lf 15906726059) (lf 15906726059))) (node (node (lf 14429642887) (lf 3342701) (lf 135253084520516) (lf 14429642887)) (node (lf 2056371) (lf 1144037459110920259) (lf 2056371) (lf 2056371)) (node (lf 66526426882121) (lf 9150485880549023481910) (lf 66526426882121) (lf 66526426882121)) (node (lf 1657386792527921200) (lf 1130538758212337712) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 127005875364007) (lf 878301994572759086) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7527172394363048755240) (lf 1630279) (lf 1630279)) (node (lf 6510338127) (lf 9371900858127027437632) (lf 6510338127) (lf 6510338127)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 130851414065166) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 107215269249088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 9298059828740921819182) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 9298122900026426048596) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3375437) (lf 134151425392676) (lf 13758472331)) (node (lf 3691307031) (lf 116561319460942) (lf 3691307031) (lf 3691307031)) (node (lf 119311307415701) (lf 8855355988668131672116) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 156136825651220) (lf 3342711) (lf 1098997070293794904) (lf 156136825651220)) (node (lf 4362592311) (lf 1144052854756982908) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509769) (lf 1135007169977630774) (lf 123709622509769) (lf 123709622509769)) (node (lf 1085497268139327664) (lf 1130534361642156102) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 57727112241161) (lf 1144021519413788718) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9371864816135868874792) (lf 1646665) (lf 1646665)) (node (lf 193520556818520) (lf 9298077857433082495048) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905775440087) (lf 7305793433487435923464) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 1071971070456479764) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1116998271643877440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 9371900848231422787630) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129453998121) (lf 9372026971011221946454) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 149536802717704) (lf 3424599) (lf 936857585955946544) (lf 149536802717704)) (node (lf 4362526773) (lf 1008922871206674499) (lf 4362526773) (lf 4362526773)) (node (lf 65426915254295) (lf 9371900851529957670964) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826572574767) (lf 1130494776001740822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1368227) (lf 3506559) (lf 135254426697816) (lf 1368227)) (node (lf 1581121) (lf 6715425583125804515368) (lf 1581121) (lf 1581121)) (node (lf 680011) (lf 9298239977124063477814) (lf 680011) (lf 680011)) (node (lf 68727329415253) (lf 1130538760896692312) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 97318121808009) (lf 1008905283517022260) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 9298122875837170237480) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 9371954905720602493000) (lf 1876163) (lf 1876163)) (node (lf 2039929) (lf 9002983960264349253640) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 107762206408726) (lf 10134610055)) (node (lf 12953460905) (lf 963880282359513160) (lf 12953460905) (lf 12953460905)) (node (lf 5839167571) (lf 7527091336166825705524) (lf 5839167571) (lf 5839167571)) (node (lf 136904835899593) (lf 1130500272620437512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3556941829) (lf 3514795) (lf 8560181070686570725444) (lf 3556941829)) (node (lf 991297) (lf 1117010363385823267) (lf 991297) (lf 991297)) (node (lf 135804653068439) (lf 7379562420672666271798) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203907735727) (lf 138002669289510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15369281669) (lf 1008898681950502947) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115943860034904130) (lf 7896026211044618059816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389402717) (lf 7896125303430559924288) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 5460866824533992112136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745452171) (lf 900819991971561526) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 810743595673223214) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 8265105227498765598796) (lf 7047258149) (lf 7047258149)) (node (lf 136905708437720) (lf 96766418878476) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 936845489046159374) (lf 1597573)) (node (lf 1062946280492531852) (lf 1135007172595253302) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986815079) (lf 1135024762163740750) (lf 7986815079) (lf 7986815079))) (node (node (lf 109962438189188) (lf 3195205) (lf 96768029491236) (lf 109962438189188)) (node (lf 134702322573461) (lf 963882483530252364) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 900818886755680308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224444023324234301610) (lf 1130484879860072462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675913) (lf 3408241) (lf 13960265798) (lf 1543675913)) (node (lf 532541) (lf 1117024662070427760) (lf 532541) (lf 532541)) (node (lf 66526963769429) (lf 7822338321638029361206) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192074449) (lf 1130522266879852612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486322021408760414342) (lf 918841538044854318) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151012359) (lf 8265042157312772997160) (lf 56630151012359) (lf 56630151012359)) (node (lf 8523604047) (lf 9371909865326282195008) (lf 8523604047) (lf 8523604047)) (node (lf 66528440148023) (lf 9002749773083725561864) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 82473304375316) (lf 4630618117)) (node (lf 131403519221927) (lf 954870336271843392) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 9150503890549486485550) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 9150666041026793046100) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723147) (lf 3539277) (lf 96768163708966) (lf 5301723147)) (node (lf 100617327796375) (lf 123158389325902) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 954862082686828596) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177957) (lf 1130500273425743892) (lf 16175177957) (lf 16175177957))) (node (node (lf 1564823) (lf 3375485) (lf 1108013065641574504) (lf 1564823)) (node (lf 8523341879) (lf 6715398561528040243240) (lf 8523341879) (lf 8523341879)) (node (lf 136904298930389) (lf 9298113876334496874550) (lf 136904298930389) (lf 136904298930389)) (node (lf 7852679219) (lf 16845946950) (lf 7852679219) (lf 7852679219))) (node (node (lf 7046766629) (lf 900818892459933748) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 1116985074618318888) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890961617) (lf 1117002666804363336) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204310421687) (lf 107761266884616) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 9002983966861419020308) (lf 2617319431)) (node (lf 62126769446959) (lf 1135012667535679552) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644899552838074382) (lf 9298122879135705120814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 108807751456828358694338600) (lf 9298240000213807661152) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3359067) (lf 1044949474571255856) (lf 12013707411)) (node (lf 4362526761) (lf 1117009266760155220) (lf 4362526761) (lf 4362526761)) (node (lf 103367511432038939215151174) (lf 9298122882434240004148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 61030076637231) (lf 138002669158422) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10773348927599102173218) (lf 783718705078321192) (lf 135255768875116) (lf 10773348927599102173218)) (node (lf 106115624304816) (lf 810740297138339880) (lf 106115624304816) (lf 106115624304816)) (node (lf 1810635) (lf 9372080996614564446262) (lf 1810635) (lf 1810635)) (node (lf 66528306044981) (lf 1130534363923857512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 792726454291169416) (lf 1080962874132160564) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455614601) (lf 9298167911833444024360) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 9298276015816687157320) (lf 1892547) (lf 1892547)) (node (lf 66528440295513) (lf 130851011411976) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 1044949472826425366) (lf 13355901063)) (node (lf 1080969475564880040) (lf 1080973869248479299) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102158438002440724053245970) (lf 8264961099116549947444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905372803241) (lf 1130522262853320712) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 98966046916740) (lf 3228003) (lf 1044949475913433156) (lf 98966046916740)) (node (lf 1007677) (lf 1135024766928781398) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 7896071254737473241142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372026984762366017710) (lf 1130534359494672422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30239724199943) (lf 1080956277062172707) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 9297978760649094119464) (lf 117111747322053) (lf 117111747322053)) (node (lf 761941) (lf 9371864829330008408128) (lf 761941) (lf 761941)) (node (lf 136905641205941) (lf 76974940848136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15906250923) (lf 918841538581725238) (lf 15906250923) (lf 15906250923)) (node (lf 8560226109437932765320) (lf 8855247898978539700270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549)) (node (lf 2056315) (lf 108861046964236) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 936857583674245134) (lf 1597575)) (node (lf 1433647) (lf 1144021519950659638) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 8265006131814288850990) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927751) (lf 1135039055815114830) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3162439) (lf 9002902910864219226148) (lf 13624254603)) (node (lf 846776247694688404) (lf 1080976073842098252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704738771155) (lf 8855337974269622157364) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727060930661) (lf 1130511268139532302) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5972877321) (lf 3178869) (lf 127556637229126) (lf 5972877321)) (node (lf 1024061) (lf 1144046255204073539) (lf 1024061) (lf 1024061)) (node (lf 66526963769417) (lf 9150503894947532996662) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507057856689) (lf 1130537660042870852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2751782949) (lf 1008913530592428078) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 9371846801737359360040) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 9372026958916594040896) (lf 17114587351) (lf 17114587351)) (node (lf 69826975031351) (lf 7305658325498614562824) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 96766955749396) (lf 9463472261)) (node (lf 105015105872015) (lf 963877535526600768) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 963865983540903982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 9372062998708729348180) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3539279) (lf 1044949473900167206) (lf 11745222791)) (node (lf 135802505322663) (lf 136352529055822) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1116991671688085556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104127590605) (lf 972858891627593748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122058542596238) (lf 3473789) (lf 1099009164921700462) (lf 122058542596238)) (node (lf 1581247) (lf 783718699374067752) (lf 1581247) (lf 1581247)) (node (lf 1117015867454570708) (lf 9150548930943806783542) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16443662515) (lf 138004682899566) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727649128457) (lf 918841538447507508) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166948361) (lf 8265096200508301541416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764496) (lf 8855392028460266979400) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310192311) (lf 9002902895471056437256) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 130851816718356) (lf 4764852231)) (node (lf 7583703081) (lf 1144021520621748288) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 9150666020136072118318) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789404873) (lf 9372063014101892137072) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 945853788350218387) (lf 3490139) (lf 9076770958549554233392) (lf 945853788350218387)) (node (lf 8120623145) (lf 1135023667417153620) (lf 8120623145) (lf 8120623145)) (node (lf 135804250415315) (lf 9298167918430513791028) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826438094895) (lf 1130534358420930582) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12148088997) (lf 864783498371137576) (lf 12148088997) (lf 12148088997)) (node (lf 614467) (lf 8855247895680004816936) (lf 614467) (lf 614467)) (node (lf 2056415) (lf 7896107289032050409536) (lf 2056415) (lf 2056415)) (node (lf 112434676557187077582258228) (lf 1130537662727225452) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1044931881915957384) (lf 1135006073083625524) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311039013061) (lf 9372026945722454507560) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 1117004865827618892) (lf 1925283) (lf 1925283)) (node (lf 8121131113) (lf 936830095748923404) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4899020805) (lf 3424565) (lf 13959872534) (lf 4899020805)) (node (lf 16308936883) (lf 1117002671837872200) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9371765743541136310324) (lf 16309215443) (lf 16309215443)) (node (lf 9150666052579048063144) (lf 1130537656016338952) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 116560313360516) (lf 3178857) (lf 8560262135479863541828) (lf 116560313360516)) (node (lf 1564861) (lf 1080987068958376032) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 9298023804341949300790) (lf 1777753) (lf 1777753)) (node (lf 1144045712696983726) (lf 1130511270421233712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88859811084653856798556166) (lf 1134999476013858856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 864783492666884136) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 1116998268757852224) (lf 15101305045) (lf 15101305045)) (node (lf 139104664330421) (lf 78074452492296) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12685025445) (lf 954870335600754742) (lf 12685025445) (lf 12685025445)) (node (lf 1663051) (lf 7084369475098456277038) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 9372026965513663807564) (lf 16443580645) (lf 16443580645)) (node (lf 2089211) (lf 9076770938758344933388) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286725) (lf 14020088513050138345532) (lf 936830095883141134) (lf 286725)) (node (lf 15906250893) (lf 1008913531129298998) (lf 15906250893) (lf 15906250893)) (node (lf 15772262603) (lf 7896026214343152943150) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 1080980466318344270) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111943) (lf 3375425) (lf 130851950936086) (lf 110512261111943)) (node (lf 3557072917) (lf 112155421147171) (lf 3557072917) (lf 3557072917)) (node (lf 46734814781461) (lf 7896071253637961613364) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449976939) (lf 1130485979237498892) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642899) (lf 3195245) (lf 129755526299716) (lf 14429642899)) (node (lf 1564843) (lf 1135030259721961539) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129722695729) (lf 1130533260654116912) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 127005875314855) (lf 1144021519011135528) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9150449844055423057960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 8855392024062220468288) (lf 16980353229) (lf 16980353229)) (node (lf 9150688575524852891828) (lf 6124994647185017716744) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 8781623034677966864398) (lf 1597587)) (node (lf 61027123585063) (lf 918841539252813888) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871693) (lf 900815588220796974) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927463) (lf 8265105231896812109908) (lf 16040927463) (lf 16040927463))) (node (node (lf 106507) (lf 3408201) (lf 127554355527716) (lf 106507)) (node (lf 1098981675319459988) (lf 1144026463994478659) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007239381) (lf 7822338320538517733428) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104396091627) (lf 1130533258372415502) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 729097) (lf 3162487) (lf 135253218738246) (lf 729097)) (node (lf 16980091061) (lf 1144050655733727352) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 1008906378532208694) (lf 123709622509781) (lf 123709622509781)) (node (lf 8892402629997261095088) (lf 1130522267014070342) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727649128487) (lf 1135002774548742190) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035937878814244998) (lf 8855355982071061905448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1585320401457348696) (lf 7822338331533634011208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672231) (lf 936845488643506184) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11074117765) (lf 3522827) (lf 108861583835156) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 1080969474624847936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 8855392014166615818286) (lf 43435743043599) (lf 43435743043599)) (node (lf 57731139051561) (lf 9371954913417183887446) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288440841) (lf 3473749) (lf 130853024677926) (lf 3288440841)) (node (lf 1107986125593821334) (lf 139651063988302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106587207) (lf 8855392017465150701620) (lf 48934106587207) (lf 48934106587207)) (node (lf 1957999) (lf 1130537656821645332) (lf 1957999) (lf 1957999))) (node (node (lf 352291) (lf 3408255) (lf 129756868477016) (lf 352291)) (node (lf 1564847) (lf 9150368779262130241576) (lf 1564847) (lf 1564847)) (node (lf 761939) (lf 9298167919530025418806) (lf 761939) (lf 761939)) (node (lf 2007157) (lf 1130533263338471512) (lf 2007157) (lf 2007157))) (node (node (lf 97318121824393) (lf 954862087988478004) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532535098123517960) (lf 8265105207707556298792) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892581) (lf 9371909869724328706120) (lf 1892581) (lf 1892581)) (node (lf 9150697582724241866934) (lf 1071971069651173384) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 91269531746326) (lf 10134560903)) (node (lf 106114751783081) (lf 954873083104755784) (lf 106114751783081) (lf 106114751783081)) (node (lf 131956429430984) (lf 9372080992216517935150) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905372803301) (lf 1130484879457419272) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 434197) (lf 3440993) (lf 134152230699056) (lf 434197)) (node (lf 434217) (lf 1080981565829988387) (lf 434217) (lf 434217)) (node (lf 118211661586583) (lf 9298276004821570879540) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192090799) (lf 1130500274633703462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 125905424130181) (lf 918841537642201128) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 9371846814931498893376) (lf 1810525) (lf 1810525)) (node (lf 136905641320629) (lf 1130538762775740532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1433771) (lf 864791194952532022) (lf 1433771) (lf 1433771)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 9150539935839179931724) (lf 7315726437) (lf 7315726437)) (node (lf 136905775456473) (lf 90169349013516) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 91268994875406) (lf 1138821)) (node (lf 15906349197) (lf 1116992774085738550) (lf 15906349197) (lf 15906349197)) (node (lf 1679437) (lf 9297978763947629002798) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 1008923970718318670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812293645844612) (lf 3522881) (lf 8560036937906308562980) (lf 900812293645844612)) (node (lf 93091568025196665124454420) (lf 954875276826345539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 9298023803242437673012) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943819) (lf 1130531059214909452) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429905047) (lf 3162479) (lf 972891882009591878) (lf 14429905047)) (node (lf 2056363) (lf 1144037463741677664) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 9298059833138968330294) (lf 5973401673) (lf 5973401673)) (node (lf 132507192107241) (lf 16845766704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715398561535624495238) (lf 864786796906020910) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 900812289685913640) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523620447) (lf 8855401031261475225664) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511283) (lf 82472499068936) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 134149948997646) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 954868679756480547) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960662733) (lf 9371846805035894243374) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 9371909876321398472788) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 3391821) (lf 936845490656772134) (lf 13758472325)) (node (lf 7986405415) (lf 117653516173379) (lf 7986405415) (lf 7986405415)) (node (lf 134704738771093) (lf 9150503893848021368884) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980484331) (lf 16845488142) (lf 16980484331) (lf 16980484331))) (node (node (lf 156136825651212) (lf 3449251) (lf 1108004269548552280) (lf 156136825651212)) (node (lf 4362592303) (lf 1144052852273938499) (lf 4362592303) (lf 4362592303)) (node (lf 136904298930391) (lf 1144014369366589494) (lf 136904298930391) (lf 136904298930391)) (node (lf 1990771) (lf 1130537660177088582) (lf 1990771) (lf 1990771))) (node (node (lf 3288670245) (lf 819754099167117364) (lf 3288670245) (lf 3288670245)) (node (lf 48933166964805) (lf 954855485617061928) (lf 48933166964805) (lf 48933166964805)) (node (lf 193520556802136) (lf 9371864833728054919240) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775440055) (lf 936856483759947784) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 1098992668220751892) (lf 13221798021)) (node (lf 1450033) (lf 1116998268757762112) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 8265105211006091182126) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 108807751488355205487820872) (lf 9298276023513268551766) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 149536802701320) (lf 3473751) (lf 8707755012281399296048) (lf 149536802701320)) (node (lf 3691421737) (lf 1008922877850550356) (lf 3691421737) (lf 3691421737)) (node (lf 65426781003847) (lf 8265105214304626065460) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856700463) (lf 1130500273559961622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1400995) (lf 3539327) (lf 134155988795496) (lf 1400995)) (node (lf 1441187619047702576) (lf 7084360464600666636328) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765696389844770111562) (lf 9372026953419035902006) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 68727329415221) (lf 14496522328) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 128104984289445) (lf 1008905279020490804) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 9371909852132142661672) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 9150666034429723279432) (lf 1876131) (lf 1876131)) (node (lf 66528440393833) (lf 118756383326216) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 936857584211116054) (lf 11208351879)) (node (lf 16174686377) (lf 963880284506996808) (lf 16174686377) (lf 16174686377)) (node (lf 7718215763) (lf 819754093462863924) (lf 7718215763) (lf 7718215763)) (node (lf 136904835899561) (lf 1130511267736879112) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5704687637) (lf 3539297) (lf 8707755023276515573828) (lf 5704687637)) (node (lf 991273) (lf 1117010363385823299) (lf 991273) (lf 991273)) (node (lf 135804116066455) (lf 7527136373262611120182) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773485231) (lf 1130522264866586662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8412526037914533249156) (lf 1008898686447255592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 8264961092519480180776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794717) (lf 8855355995265201438784) (lf 794717) (lf 794717)) (node (lf 139104933028053) (lf 7305541231908302716936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15772016811) (lf 900819985864613942) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 7822230230848925761582) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 8855401037858544992332) (lf 7852630117) (lf 7852630117)) (node (lf 1121531563521933528) (lf 936856484028383244) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 7969786151448175050766) (lf 1138823)) (node (lf 1062952877965000844) (lf 1135014320695902262) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12249124504285601153092) (lf 864786791201767470) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7047274567) (lf 1144031961552699470) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3227973) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 103915996881045) (lf 1008918477656555596) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 7822320306140008218676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941613) (lf 1130485979371716622) (lf 1941613) (lf 1941613))) (node (node (lf 188437) (lf 3457393) (lf 8560262136579375169606) (lf 188437)) (node (lf 8389140541) (lf 1135039055815114787) (lf 8389140541) (lf 8389140541)) (node (lf 6510288981) (lf 7896125297933001785398) (lf 6510288981) (lf 6510288981)) (node (lf 132507192074417) (lf 1130531062973005892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8486322024707295297670) (lf 95668451000366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8855337967672552390696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 90169885884436) (lf 2483200005)) (node (lf 131403519221903) (lf 963875879145439267) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 9298077843139431333934) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 9298239993616737894484) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3359055) (lf 107763280150566) (lf 5301723143)) (node (lf 135801968418983) (lf 131948912164931) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 963869282075787316) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104396091597) (lf 1130511268542185492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1826967) (lf 3391869) (lf 15570960488) (lf 1826967)) (node (lf 8523341871) (lf 7084333443002902364200) (lf 8523341871) (lf 8523341871)) (node (lf 136903762026697) (lf 9371900852629469298742) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986896979) (lf 138003206504536) (lf 7986896979) (lf 7986896979))) (node (node (lf 57727112224777) (lf 918833285130780707) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 1134999473396236328) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305049) (lf 1135017065582280776) (lf 15101305049) (lf 15101305049)) (node (lf 135805995245751) (lf 936857583271591944) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 118757188632596) (lf 4764803079)) (node (lf 7583703087) (lf 1135014321366990912) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556937) (lf 9371909855430677545006) (lf 123709085556937) (lf 123709085556937)) (node (lf 108807751488355205487591464) (lf 9298276029010826690656) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161191059) (lf 3391835) (lf 13960085552) (lf 14161191059)) (node (lf 532535) (lf 1117009263874179139) (lf 532535) (lf 532535)) (node (lf 103366625961301253300994070) (lf 9371909858729212428340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826438291535) (lf 1130522263792844822) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10773348921001831055364) (lf 878297596123529256) (lf 134156391448686) (lf 10773348921001831055364)) (node (lf 1597507) (lf 7822230227550390878248) (lf 1597507) (lf 1597507)) (node (lf 2056413) (lf 7527172407557188288576) (lf 2056413) (lf 2056413)) (node (lf 66528305913909) (lf 1130538761970434152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1044931881915957412) (lf 1080971125033140276) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906183) (lf 9371954888128416448552) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 9372062992111659581512) (lf 1892515) (lf 1892515)) (node (lf 8121147497) (lf 134149546344456) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 1071971070590697494) (lf 13356032135)) (node (lf 1466419) (lf 1080973874818842696) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8855256909476329340980) (lf 14430150867) (lf 14430150867)) (node (lf 132506789159081) (lf 1130531058946473992) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 116558232961156) (lf 3260771) (lf 1062963874422947908) (lf 116558232961156)) (node (lf 516139) (lf 1144031961552699459) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 8265006136212335362102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1080995317913796782) (lf 1130537658029604902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 56628540203047) (lf 1080971124227833896) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 9371765736944066543656) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 954868679756595264) (lf 8389369933) (lf 8389369933)) (node (lf 136905641074869) (lf 6051171642093026263048) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11476967565) (lf 100060793167926) (lf 11476967565) (lf 11476967565)) (node (lf 8560262138234951729288) (lf 9150395804158429397038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 8855446073854818779212) (lf 7852564517) (lf 7852564517)) (node (lf 1024123) (lf 972891878117277708) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 108861181181966) (lf 1204363)) (node (lf 26941189316623) (lf 900825489529700416) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601103884) (lf 8855301942174068244526) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927719) (lf 1144046255204073550) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3211591) (lf 108862657576996) (lf 13624270987)) (node (lf 1098981675319574692) (lf 1117004865827602499) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311307530389) (lf 9150485879449511854132) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727060930637) (lf 1130512367651176462) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 729111) (lf 3195253) (lf 9003074066341757288518) (lf 729111)) (node (lf 12953559221) (lf 1144046259834699888) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 9298077847537477845046) (lf 6510288969) (lf 6510288969)) (node (lf 132507057660081) (lf 1130538759554515012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 22542605918217) (lf 1080959579020197934) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 918826688195428392) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827031) (lf 9298276011418640646208) (lf 1827031) (lf 1827031)) (node (lf 113038991888536552793096246) (lf 936839991085285384) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 936856484565254164) (lf 10000343173)) (node (lf 131403384938639) (lf 1008911880586788928) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1080959575597367342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642343) (lf 9372081013107238862932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95667109314694) (lf 3277139) (lf 13960003622) (lf 95667109314694)) (node (lf 135801968320663) (lf 138546787237955) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 1135006070466002996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484325) (lf 1130522263658627092) (lf 16980484325) (lf 16980484325))) (node (node (lf 1843393) (lf 3506557) (lf 15973613678) (lf 1843393)) (node (lf 17114341567) (lf 7822203205952626606120) (lf 17114341567) (lf 17114341567)) (node (lf 1117012018962530504) (lf 9298122883533751631926) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16577880275) (lf 138005085552756) (lf 16577880275) (lf 16577880275))) (node (node (lf 7046766601) (lf 98961281417251) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 8855392010868080934952) (lf 57729259970569) (lf 57729259970569)) (node (lf 843877) (lf 9150539933640156676168) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 108860778528776) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 134150351650836) (lf 2617434119)) (node (lf 7583834161) (lf 918844280247222339) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898653896) (lf 9298239972726016966702) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789404841) (lf 9372081028500401651824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3539291) (lf 118759067680816) (lf 1220629)) (node (lf 991287) (lf 1144030862041055299) (lf 991287) (lf 991287)) (node (lf 135804250415303) (lf 9371954894725486215220) (lf 135804250415303) (lf 135804250415303)) (node (lf 110621361578709332567834702) (lf 1130537656955863062) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11342749829) (lf 878307491728326696) (lf 11342749829) (lf 11342749829)) (node (lf 680003) (lf 9150395800859894513704) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 8265042170506912530496) (lf 1728715) (lf 1728715)) (node (lf 112434528969722038816768052) (lf 16846258284) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1044931881915941000) (lf 1135014320561684532) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 9298275998224501112872) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1135019264605536332) (lf 1990851) (lf 1990851)) (node (lf 8121131097) (lf 7969660049559096819724) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 335881) (lf 3359035) (lf 9076770944255903072278) (lf 335881)) (node (lf 12282388627) (lf 1135017065582231619) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7379562419573154644020) (lf 14430134419) (lf 14430134419)) (node (lf 8855486620552901755048) (lf 1130538755527983112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3211625) (lf 8707836088069808390212) (lf 1237015)) (node (lf 1548467) (lf 1117015860944044067) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 9371810780636921724982) (lf 53332287348821) (lf 53332287348821)) (node (lf 1974385) (lf 1130512369932877872) (lf 1974385) (lf 1974385))) (node (node (lf 88859811120682653817520134) (lf 1135014319756378152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 7822284270745919422504) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 1135012667535769664) (lf 15101305037) (lf 15101305037)) (node (lf 134705544077493) (lf 5534689829625983565832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11879620749) (lf 963870386754863158) (lf 11879620749) (lf 11879620749)) (node (lf 5302231115) (lf 7379517380278345973806) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 9298276018015710412876) (lf 15638241477) (lf 15638241477)) (node (lf 2056435) (lf 118756651761676) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 548871) (lf 114852565098911132447113276) (lf 81373390077966) (lf 548871)) (node (lf 12684927117) (lf 1080963977066709046) (lf 12684927117) (lf 12684927117)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 1117009263874179150) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111941) (lf 3408193) (lf 134150485868566) (lf 110512261111941)) (node (lf 7852171301) (lf 112155421147203) (lf 7852171301) (lf 7852171301)) (node (lf 64327403610181) (lf 8265006135112823734324) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960235) (lf 1130512367516958732) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145171) (lf 3244397) (lf 130855037943876) (lf 118209782145171)) (node (lf 2056383) (lf 1135030264486920288) (lf 2056383) (lf 2056383)) (node (lf 66526963769431) (lf 8265042165009354391606) (lf 66526963769431) (lf 66526963769431)) (node (lf 1657386792662171696) (lf 1130534360165761072) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 127004935774343) (lf 878300895061114926) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 9298023796645367906344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826911) (lf 9150539929242110165056) (lf 1826911) (lf 1826911)) (node (lf 9298262528114529304756) (lf 7305586267904576503816) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 118756785979406) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 105564055650368) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 8855337970971087274030) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577798375) (lf 8855401042256591503444) (lf 16577798375) (lf 16577798375))) (node (node (lf 106501) (lf 3424585) (lf 129753378816036) (lf 106501)) (node (lf 1499191) (lf 1144026468625399884) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 7896125296833490157620) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057873101) (lf 1130534357884059662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1261056275651919880) (lf 3252619) (lf 1044953874765250648) (lf 1261056275651919880)) (node (lf 2072765) (lf 1144050653250650179) (lf 2072765) (lf 2072765)) (node (lf 119311441764553) (lf 1080963973643878454) (lf 119311441764553) (lf 119311441764553)) (node (lf 1085498367919390896) (lf 1130531063107223622) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2751782921) (lf 1135014320159031342) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 9150503887250951602216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401457348696) (lf 8265060189303468556360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672215) (lf 8560081958509419560968) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 972891878654148628) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 1080969471201927232) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 9150539919346505515054) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528037642313) (lf 9150666042126304673878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 149534520999944) (lf 3539285) (lf 134151559610406) (lf 149534520999944)) (node (lf 1107989974220062870) (lf 963886874261880899) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426915254343) (lf 9150539922645040398388) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856897103) (lf 1130538756333289492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 417827) (lf 3441023) (lf 130856380121176) (lf 417827)) (node (lf 17114325167) (lf 9297942731852075089960) (lf 17114325167) (lf 17114325167)) (node (lf 761931) (lf 9371954895824997842998) (lf 761931) (lf 761931)) (node (lf 68727597867123) (lf 1130534362850115672) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 128104984289447) (lf 954870335466537012) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 8855401018067335692328) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349)) (node (lf 9372063017957162926262) (lf 13959757832) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 96767089967126) (lf 11208302727)) (node (lf 132503030849705) (lf 954873077803057219) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898653896) (lf 7084369478396991160372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789388489) (lf 1130485978969063432) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 696341) (lf 3473761) (lf 936857587298123844) (lf 696341)) (node (lf 991285) (lf 1080981565829988419) (lf 991285) (lf 991285)) (node (lf 135804116164759) (lf 9372062981116543303732) (lf 135804116164759) (lf 135804116164759)) (node (lf 140203907735783) (lf 1130511269750145062) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12148056197) (lf 107213658636328) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7527091329569755938856) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 918839882334961728) (lf 6510321749) (lf 6510321749)) (node (lf 139104664576213) (lf 16846323828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400971) (lf 864791188510081078) (lf 1400971) (lf 1400971)) (node (lf 128107668971721) (lf 7379508373079091216430) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 9298113888429124780108) (lf 7852597349) (lf 7852597349)) (node (lf 136905641238745) (lf 91268860657676) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 7231916388498450808846) (lf 1204357)) (node (lf 846773498378748044) (lf 1116992771199623222) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 59928551710789) (lf 9371765740242601426990) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 1080981565829988430) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3547567) (lf 91270471270436) (lf 900812293645844612)) (node (lf 99517816152213) (lf 954875284275494988) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 9371810779537410097204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943787) (lf 1130534357749841932) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145159) (lf 3285391) (lf 1044949476047650886) (lf 118209782145159)) (node (lf 1126004373065187498) (lf 1117024657037197347) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901719) (lf 9371846809433940754486) (lf 8120901719) (lf 8120901719)) (node (lf 132507192107217) (lf 1130512371275055172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486322024707362447522) (lf 900827139535339566) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 56630687948871) (lf 7822320299542938452008) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376054863) (lf 9150548936441364922432) (lf 6376054863) (lf 6376054863)) (node (lf 69827109511255) (lf 7305649318299359805448) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 936831195797438484) (lf 1409392645)) (node (lf 131403519221931) (lf 954868685058244672) (lf 131403519221931) (lf 131403519221931)) (node (lf 121510062301325) (lf 7896125293534955274286) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 9150593983432754987092) (lf 16040911047) (lf 16040911047))) (node (node (lf 112159649513604) (lf 3440973) (lf 8560081975002093977638) (lf 112159649513604)) (node (lf 7986405399) (lf 117660831105102) (lf 7986405399) (lf 7986405399)) (node (lf 134705007206597) (lf 9298077846437966217268) (lf 134705007206597) (lf 134705007206597)) (node (lf 15906726093) (lf 1130485979774369812) (lf 15906726093) (lf 15906726093))) (node (node (lf 1279072875734794252) (lf 3187075) (lf 14497218648) (lf 1279072875734794252)) (node (lf 8523358271) (lf 1144052856904466556) (lf 8523358271) (lf 8523358271)) (node (lf 136903762043081) (lf 8265096208204882935862) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986913395) (lf 1130538759688732742) (lf 7986913395) (lf 7986913395))) (node (node (lf 26940786647049) (lf 864790095440904244) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 963862685006020648) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321433) (lf 954873077803106376) (lf 15101321433) (lf 15101321433)) (node (lf 136905775308983) (lf 7969876220142187741192) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1105927) (lf 3408153) (lf 1107999867475509268) (lf 1105927)) (node (lf 3288719401) (lf 1116999922857476160) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879339945998) (lf 8855401021365870575662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 108807751488355205487820840) (lf 9372062999808240975958) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5570224147) (lf 3490135) (lf 108863462883376) (lf 5570224147)) (node (lf 450613) (lf 1080980466318344259) (lf 450613) (lf 450613)) (node (lf 65426781003799) (lf 8855401024664405458996) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826438324303) (lf 1130511268676403222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1466531) (lf 116561319460899) (lf 135255500439656) (lf 1466531)) (node (lf 12953575601) (lf 7379508369780556333096) (lf 12953575601) (lf 12953575601)) (node (lf 1827037) (lf 9298276005921082507318) (lf 1827037) (lf 1827037)) (node (lf 68727597867093) (lf 16846094424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 128104447385737) (lf 1008913530995081268) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013063) (lf 8855446054063609479208) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 9298239987019668127816) (lf 1925351) (lf 1925351)) (node (lf 66528440393817) (lf 127552476479496) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 108861718052886) (lf 13355835527)) (node (lf 16174817457) (lf 1008916280780783688) (lf 16174817457) (lf 16174817457)) (node (lf 7718232147) (lf 7822239241346715402292) (lf 7718232147) (lf 7718232147)) (node (lf 128108474212521) (lf 1130512367248523272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283283) (lf 3162467) (lf 108864805060676) (lf 117110136283283)) (node (lf 516157) (lf 1117010368419266646) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 864791189248278582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203773452463) (lf 1130531060959739942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1368103) (lf 1008898681950724136) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8855256902879259574312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820749) (lf 9150503900445091135552) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028021) (lf 936825697433911304) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879669925) (lf 900827140072210486) (lf 11879669925) (lf 11879669925)) (node (lf 8560262142083443769540) (lf 7896017207143898185774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 9150548943038434689100) (lf 7315693637) (lf 7315693637)) (node (lf 136905708339416) (lf 107761535320076) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 96766553096206) (lf 1204359)) (node (lf 1062952877562298508) (lf 1144014371850010678) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12249052438445024641036) (lf 7822284274044454305838) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047274535) (lf 1117015860944044110) (lf 7047274535) (lf 7047274535))) (node (node (lf 9814001136676590682123) (lf 3293509) (lf 107763145932836) (lf 9814001136676590682123)) (node (lf 134702859460757) (lf 1008918479804039244) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 7896107282434980642868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727060930667) (lf 1130494775464869902) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5972877333) (lf 3482023) (lf 8707836089169320017990) (lf 5972877333)) (node (lf 499765) (lf 1135039058432458864) (lf 499765) (lf 499765)) (node (lf 5973385289) (lf 8265060179407863906358) (lf 5973385289) (lf 5973385289)) (node (lf 132507191877809) (lf 1130533261996294212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1384489) (lf 107214061289518) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 9150485872852442087464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114603743) (lf 9150666030031676768320) (lf 17114603743) (lf 17114603743)) (node (lf 69826975260727) (lf 6494001586253917896712) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 91269397528596) (lf 4630683653)) (node (lf 96218744414351) (lf 963875884313002048) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 9371864819434403758126) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 9372026969911710318676) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3408207) (lf 9002902911963730853926) (lf 5301985295)) (node (lf 135801968418967) (lf 131954482479182) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 1008905279020580916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980517101) (lf 1130512368053829652) (lf 16980517101) (lf 16980517101))) (node (node (lf 1564815) (lf 3416479) (lf 1071986467645800556) (lf 1564815)) (node (lf 12953575607) (lf 7379481348182792060968) (lf 12953575607) (lf 12953575607)) (node (lf 136904298930377) (lf 8265105215404137693238) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577896691) (lf 138004280246376) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288670217) (lf 918833290969448500) (lf 3288670217) (lf 3288670217)) (node (lf 57729259986953) (lf 1144006672785195048) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101305041) (lf 1144024264971239496) (lf 15101305041) (lf 15101305041)) (node (lf 140204310323415) (lf 7969885227341442498568) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 127553281785876) (lf 1543626759)) (node (lf 4362477609) (lf 1144019869408149568) (lf 4362477609) (lf 4362477609)) (node (lf 132505178579145) (lf 9150593962542034059310) (lf 132505178579145) (lf 132505178579145)) (node (lf 108807751488355205353373736) (lf 9372081019704308629600) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3440987) (lf 8560262124484747264048) (lf 12013723795)) (node (lf 8120705079) (lf 1117009268907638868) (lf 8120705079) (lf 8120705079)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438291503) (lf 1130531059885998102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88255274414891845003001860) (lf 810740302842593320) (lf 135255903092846) (lf 88255274414891845003001860)) (node (lf 565315) (lf 7896017203845363302440) (lf 565315) (lf 565315)) (node (lf 1827027) (lf 900825483825446976) (lf 1827027) (lf 1827027)) (node (lf 68727329300565) (lf 16846225512) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8560081976655523119240) (lf 1116991674574110772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 9150666016837537234984) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 954875276826361932) (lf 1990891) (lf 1990891)) (node (lf 8121147481) (lf 936826797213990924) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1122313) (lf 3457327) (lf 1098992668354969622) (lf 1122313)) (node (lf 12282405043) (lf 1117002666804314147) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 9150404814656219037748) (lf 16309199059) (lf 16309199059)) (node (lf 136904835670185) (lf 1130533257969762312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 116560313360530) (lf 3309923) (lf 1071971073677705284) (lf 116560313360530)) (node (lf 1007679) (lf 1144031966183538774) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 8855301946572114755638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144046262788374702) (lf 1130538757541249062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 88858040197222780681601030) (lf 1116985077504344104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 7379562412976084877352) (lf 112713432342661) (lf 112713432342661)) (node (lf 761933) (lf 963875879145553984) (lf 761933) (lf 761933)) (node (lf 139104664461525) (lf 936826796945555464) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15906201765) (lf 107214598160438) (lf 15906201765) (lf 15906201765)) (node (lf 8560262142083443769480) (lf 9297969756748374245422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 9150666036628746534988) (lf 6778560549) (lf 6778560549)) (node (lf 1040507) (lf 1044949472155336716) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 972891878251495438) (lf 1335435)) (node (lf 61026184060967) (lf 900825483422752832) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 9150449847353957941294) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 1135043453861691470) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3293511) (lf 13959987236) (lf 13624500363)) (node (lf 1098981675319574676) (lf 1117004870861127756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134704470319301) (lf 9298059832039456702516) (lf 134704470319301) (lf 134704470319301)) (node (lf 68726792429645) (lf 138002669092878) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 172041) (lf 3277173) (lf 129755660517446) (lf 172041)) (node (lf 1581245) (lf 1135043456478969976) (lf 1581245) (lf 1581245)) (node (lf 8120967257) (lf 9371864823832450269238) (lf 8120967257) (lf 8120967257)) (node (lf 132506789224625) (lf 13154345028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727112241189) (lf 1080971124630487086) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 7822338313941447966760) (lf 127008023044231) (lf 127008023044231)) (node (lf 2089183) (lf 9372062987713613070400) (lf 2089183) (lf 2089183)) (node (lf 140204444672243) (lf 8560036922513145774088) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 9002893894868871446548) (lf 11074084997)) (node (lf 131404458745999) (lf 1008911876090257472) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 1116988373153202222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243881) (lf 8855446079352376918102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739465) (lf 3375445) (lf 118758396592166) (lf 1006739465)) (node (lf 855784546461073558) (lf 138551552344142) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 1144013269854961716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15906676941) (lf 1130531059751780372) (lf 15906676941) (lf 15906676941))) (node (node (lf 1835200) (lf 3539325) (lf 16376266868) (lf 1835200)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454570696) (lf 9371909859828724056118) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577880243) (lf 138005219770486) (lf 16577880243) (lf 16577880243))) (node (node (lf 97318121824421) (lf 98966985883700) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745161) (lf 9150539916047970631720) (lf 57730333745161) (lf 57730333745161)) (node (lf 942181) (lf 8855401035659521736776) (lf 942181) (lf 942181)) (node (lf 9372063017957968363734) (lf 972891877848842248) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 135249863294996) (lf 4764917767)) (node (lf 11879702697) (lf 918844288233209928) (lf 11879702697) (lf 11879702697)) (node (lf 123159329734856) (lf 9372026949020989390894) (lf 123159329734856) (lf 123159329734856)) (node (lf 136904835915977) (lf 9372081032898448162936) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 172051) (lf 3318163) (lf 9076843016143592292400) (lf 172051)) (node (lf 4362510377) (lf 1144030866671910996) (lf 4362510377) (lf 4362510377)) (node (lf 119311441649815) (lf 9150666023434607001652) (lf 119311441649815) (lf 119311441649815)) (node (lf 110621361578709332567834670) (lf 1130538756467507222) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15369314469) (lf 900812289282998307) (lf 15369314469) (lf 15369314469)) (node (lf 1614019) (lf 9297969753449839362088) (lf 1614019) (lf 1614019)) (node (lf 2056403) (lf 8855337980866691924032) (lf 2056403) (lf 2056403)) (node (lf 112434676557187076642734132) (lf 1130537662861443182) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1400875) (lf 1144013272338382900) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9372062974519473537064) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 1144026463994495052) (lf 1990819) (lf 1990819)) (node (lf 8121032793) (lf 81373255860236) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 598025) (lf 3391803) (lf 118757322850326) (lf 598025)) (node (lf 16308953267) (lf 1135017070347386952) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 7527136372163099492404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150634525732254580904) (lf 16845438984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5838659603) (lf 3228009) (lf 118760409858116) (lf 5838659603)) (node (lf 1548459) (lf 1117015860944044099) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 7527172402059630149686) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856946281) (lf 138002669371440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811120685952352403462) (lf 1144006672784883747) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 7896071247040891846696) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980386013) (lf 1144019866924728384) (lf 16980386013) (lf 16980386013)) (node (lf 9298276040563618513108) (lf 936830095480487944) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15906250917) (lf 963870381587324982) (lf 15906250917) (lf 15906250917)) (node (lf 5167996939) (lf 7527091332868290822190) (lf 5167996939) (lf 5167996939)) (node (lf 15638241445) (lf 9372062994310682837068) (lf 15638241445) (lf 15638241445)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p40288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3493a44f589ea155c27b51f980ea47e296bc47509e54b5639b86070bc14b4e244836ea5a3181c2549276a30f0d7c8c352cf80864a5a95fc2b1257d4b3644189010c9d4b2e30f84d1072d4b26032808e858f18cc03483a6858b0b1418182c6a58f17ec3f3867ea4b7050492d52c58efe09ec3c152bf82864afa961c143055a06a40be927d0ca94b062ef85d1046201b40c852bf8c2e01740be43a186c20e8295ec3ed01210a9603783a485430a9417e82a0a3af01d48eb52bb89ba0e8295cc7a910454ade16f92b585da0ba4645478981a203ca3c1c7890b921e0a959c4550afa110a958c7510eaa3622957c6150ca54ab62508562a5571cdc3c052a5867e0afa898d2a5224e1f7489852a9816e1b34810518384561fdc8c152a7852603ca0aac14100620552952c7df0fb644aa3e3c0d101f11f0e3e185d10f8d4a8e0a581958c6a065220ec33908394a8605e81e70132085a94fc35f0af615f41c4488185f2223c440529d8b3a13ba94dc2110432079c05752998f821efc15e84f0a52f0264057529588ee1d0a86dc89d123b24c448e50d7a1b6435a949c14d03ce009a948c2ad02f94a3e00c85e0a51b188c945c35907294a261ac8061072d4a1e431891f921e247a942c04b01e94a0e0a586310bc14a06328927f82f649f637c88fa928325044a188bea4f7079412052798e9e2d52248c4911272230e49688c2a2ef1fd48bb527786be0f8c93ac041070d49ce2f087fd0e7a158a938c6250cf549be16e82eb19d549b60a091cf02b124d649a883b9076238c2d3526b86ae0db2934c92f1135499e1568b64a4cb05040aa526380ca022a930c6250cf149763fe925ca4bf1bd40f2830ea4bb1ce42b1525b850a17ac01a8156a4b317a41dc8652a4af1dec407525581a203d2929c3fd0ad2105a928c59f0692209a922d2450b4d493e2c08373087549363fd859b0f762092925c33d0ff61e7c4125221865a4882924c7770ece1782923c7f70f1e205a922c34d11d223ac44548118ff60cf42cb88250c5a0c842bf88110d0e03da921c597247910760f28261048d106620c8547083949063fc85830eda204a91fc5750d3a45da91ec7fb067a209a91dc585102103ee364913c81ef1fe440788110e6e18042f0409381ee003c07d40918126002c048483180960e0a417c009106220ba91cc68d08150ea603983a8a46f1fec3cf88250aae1d0a91ac5a9103a437e8b988e090a324b442843a986c213b431983a8a1af435c3eb90dea1b71f7c3ea90daa46717f41c052318e06184432a520986c24822411c343104548be256853aa45b1c5c37b44af8e3e0f44340449f893e12bc2b1522b829618ac0e38190a40b001c0009204a45309fc18752278b0210fa912c7750fd9488e13b82c0a4430c541a65133a442449c3eb9132a4431f7c3ea912ca43f24bc47d521d81a20442414c7fb10510e8e1b083a2a43711d42b152198c0610cc1c4490d925e243241ac8351241485e7538562a42b218447e52138c1601341c2521191be225a430c93110c1483e39b87c48747137c1e783a2a41b0f44905c6292401482626f83cf074d481e069830e90cf0344024829901f120e641c8866a40b17a432991cb06dd480e1b083a2a4030d841d251ff8c5e18dc12151f986c247e28c0c15d004d22e68c088b8a3fb1a1c37851fb8ff606543188635105147e631b83a4a3ef18d40c951f5829606528f9c1e504be091a45ac8b5128623828f8c581097147be31991ed86c20ea28f5d1d10b5147a61b086370751479e0a58637032947962be84550875478e18f8352924f250c45a4907924e241a8f0c7370efd477e2be843aa3bb0c948edc7f9102147664988892a3af18dc0c951d591c223264a188c8a3a72154471483f907e22e28e8d17511c5233e47588ce907b20f4465426584ca0d4a8e7c89711be21928e6c31f23592346449893111a1208e3fd8822a397224c49888fca3930cbc19a8c10a2d3170c8b48902a38f1d4418c88029223244438351c58c5a1bc28e1c1e50485470631386788d0717143e046818d02171434151bf8ba2175c37851bd8b8a171c37851bb908224f28dcc0a30d2a46b28dbc62d0f8146d636491b123671c24488c9411286244248ac83f122946c63fb85930d92205a8d1c317234546be0a6814f061d46b60f28214a2cf1fdc3649166a35721a44978890a353101c2b151a78ff20c9c3608812a34b192438451898fea46228d1c7f50af21d444014873910e215649b8854905b0c8c0f2825f02b64684218821083c720b443981e2a343056c8cfc323041d46761b183650ac5466e280846b0929466623584d6a32f02b40b38216a32b03743a284baa32709dc8c8c1e506460c3a8c7c579025546368ba8886a31708540ad8272a31315e440151878c0e0e1a446c85f0df324bc43446f78dee173c37c48439086223243cc84310f146163fb8593103923be41688ef0b85460e8be881ca303245c4a4517f845645f64a48877922e21da43ac94310e945ee23a84baa2f305840ec51778e0e20144899175926e24d28b9c943128145c60518214a2df079412f916d864608428b5c5c311f645a649788eea2cf0cbc2c9881d22cb0d3442dc94112862212420c84110b5458e064916190aa24dc424515f8b1616a28aec56d062604aa8adc2530d9a1c222d6c405087116ae2d685430b55) (ReplayFast.packedGroup 6 0x2286450887102f5422e845909103424232845c1a90372422a95bc233254f18c40c852998c6e0e9a93fc629074d495e8ce9368a48f18d494c52438c2e4b0a91fc7f5247d224e30b8892a3f7179497f51c78c2e49fa4a1c61726e124de30d92f4925f0f849a2492d829647ea494c35f272d245e038931c91e30ab4478490f86be4b5247cc061262923de1ac92ca91eb018499948f386964ada475c0d3254d23a63fc92569023204492148df8b22491a403c7f5100d054e0a0815282b305040ac41578282055a1b5c35706d50dc61ab837082ff050c0bf4177828605da1cbc359072d05ee0a1817a82f3050c0bc48198fee206240fc7f7103d206e3fb881a902f1fdc40b48dd8fea471a401c7f510050e661ac8398900b1fd4402481d8fee2072447c3b925a5025e447809690bb223c42e484d911e2132422c8eb1089220e47588e8906f220c41b483391be20ca44fc8df113d22c648b88b09153245c454484b922e212a453c92d114d21ee496887a905724dc41542f9926e0be2456c937115921fe4a1887e88e7243c23948db921e24a2004c92f0011170e47c85c291b323dc2e148d791ea170a46ac8f30b85153646e854c91a7235c2a648bd91b2153243fc8d30a99211646d854c905723542a64473917a11ca17cc87f05f1025e4228096801320ac00448339066002241bc83700114e6e31783a0a673016c99c539980ca4c9297cc06125f10aee1da82ba854b0d8415252958ffa4a522f8c5f102a94a36030928ca4730d8c91c523b8ff248ea92dc1b324b520c61af8830874701cc1d1521986be4862919c35f2465482603992088e871ff43a148218ff62082412c7fb1049209e3fd88268323052c0c8418f8296063a205c363081505b60a4816c831b052c0c6438386be0e0a1c4c35f07111a4e3ff8692901f1fe4407480d8ff22032405c7f910150e9e1b083a68503053c140447f86ca11fa409c7f91025462618d9188870b0d7c1c2438186be0e028fbc07123ed4d2e319934aa62f01b498b524d86864932928c7fb24a1479e03a91e6a4270d7c90951a78b0a469a9cbc42b07094e56184830505814e4e01385d303214e4623a84eea71f0714046536f8dfa1bc21b7c3b906dd05f630b814326de05f2149c293061d0866033814b038a08c40c8421384260bfc10c538d879a48029c5c6ff0c994e263199200a70f01041e6808ea70b01a490052d3806e4b4a449c1a511254e0e03493818c5e4802163c3d706c21374163537f8d0e1b0a9bac06726e9487e02083ee90d31854434921f255d4c4e3019312a6fb4644139537980ca02229a7c33f23254c76068937890e3220c43852ff83724d3a44dc1a9263921a60a1835910d2226c0be92ff072d4dee2618110a6f30af40885377807a498a9bac1c5011149fe0d281432462087c93f537380c6022a940c0891263003405e48938286087c3819280891b49f432844858222003c04443958c5a1a1c2f0436f806e49648e592d286db00dc1ac886b10e224c4441889311420db41b78397072a1234242858f07fa232e2a688cb09ad4dc60d487d525224dbe93e8652a3ef052c15e91f6a41f1f8c907536d855e134468252bb8c664aea9b5c8e3118324dc46052d386ae17a4969535d86b24d729b4d25d0ac6036423f52ad89624ab29b3c143044e05ea9b2c35706dd4d8e0a1817ca63b050c30b931ca6c30c9418752f582864ce411392f4832b01c40a582bd03294d7e2bd85baa6bb13241cb52db82864b6a9adc4ab0a794d6626993578a9a232e465892d11ad4d5603791eca6a717a430887030ca120ee41d88c0a6a31a242b151e980ea47a29a7c7050ca1138e27484e2a69b21c42e1888311f1127624e8562a6970d8403984ed074d4d262c084ba91e3069c02986210fa223c291ac58d246924164988904a68f17cc247875ca68b01040475343807a023a97bc5fd25ed248e438875d1106248a9a0c04101154bde25592f690fb250c43e82f8a67f0c8c151533d8e6e1efa99dc19701214ce630d844725154cde2eb86f4a66b123c5aa533385564be2998c03d01150e961b0862907b20e928ebc14b23ad23c6948872f0f3a23c443844c18f5e0b1225ec4bd0aa2130298dc06126354cbe18f820ea65b1ebc27a438786be0e1a995c03d01114ca62e386f4a64f15742ac84eea64b00ec04453238bf619fa990c2ff04814c7e01d808aa63b0aac0be531386be011c989531ba5e64ba4948c14325214c6634286a0a62f08c4915531586b20ac496592f925d34ba444f5313886e0e1221ac4350846158a271c4e30ac54c4610d80bca61f010c057530d8f3e178215dc05525e50ad615a82bb061d24ae1e5867c91e3220c4954897926223c42e141938296064a41ac835112d249648d892f12494c2e31483cb0bfa19fa984c09901794c1e0a1805325231884948530586ae00b41b753038d0e1bd2980c70d0c4a1bd297fc4c325fb0a9c08852f786be4bda96cd2d90d854bee0169274a5ef012c97b52f98286188c0be52f787c20e1a97ac89f25d205ea979c3590c3e131c1cb52cda59a21c2978c00b0036181c2548386a5df050c05b817aa5db08040f8830ea5d7476444e52e991be21ba973c55908714b962f28652a5c718b43e492e18bae1bea96fc65325164b7693488faa5b7087c0bd52d98bae1dfa93ac3570be6121c1b744f786c2)) (q (ReplayFast.packedGroup 6 0x1a9e35386b10bc1553e1b2836109e155363018601096d552e2ce87af021a13caaa4c7ff2a8f1a342b155458ada5252aa1c0f10eea12f2aa0c1050216009aa9fc58d0fee15b4415553d88ea149c25c553b86be0d8c21c55398ad253d2a9bc7690ef21782a9ac58d28fe54ce86f85a6aa6317442e28784aa5f0fe41f8862923d951fe199947eaa5b474c2d3552ba3a616a2a94c5ab0192549e42688ecaa4b15742ac84f2aa47119421e5521a1e63f041d8910eaa3f1a24205551d88d6140c24a551b8c761fb2a8cc7a70493166c412424584920c14122551788d621faa8ac1810589544e375950caa231e2c16054f38f1e53caa87c5972a1b0d1c413550b928e206aa84c85b1035541e36d917f103d541631a818e81b711f406d55038642476aa80c06d031953a69a59299058124e6a748938a9ff166c91e5479845651e422754a981ba52a2a7ec575100953ee06a94f98e7a11faa7bc7a9104951fe2c6947ea9eb0ff420d54f388d6140426b54f187f60d9c21c54ef8ede203aa76c32f12231b242c98910a9d71b1440e54e991861252a73c1892549539641988d8a9c71ecc3dc94e18d661aa42f054b18b2252c2a6fc32f103552ce2c994b2a9bb24fca4354db86321d6440154d9919e135aa4ec9110e0e1524a4e8912a97315fc19385970686476c41288270d5a52e2a60c3272981535e1b384b6a9ab056c14d54d38d962072a68c3fb10fd533e13b829ea99b1db4a6254cb8ab210faa64d18d1009531e2ae843ea98b0c9ca61c57f101d53062bf949ea97f181c1c254bd8c62063aa5dc897113952e631680f6a96f45cc40e54b590ba231aa59c6c9103952c63c7881a8e17192412d870aa95f0c6c2bc8695100952b60ad829ca95711d427854a98e8a0a7aa53c3fd089d52960368026a9471b2c48854a18e9e1d4464a549f8d6e476a488c91110395276456841aa93718cc1d054998db62072a42d4850891525e3c8879b1c8d5256072812aa927207445c844ea9230c24108548f88ea12daa46c3050421522e051812ea91315c43a78802a90f1d3c8c454859172207a8abc79122ad2116422894a8937126c2b154838f36206aa40c33328ff1e4440d547da8ee105aa3dd1bd0c4a19f2a3cc879117551de4588858919f233c4a554758c664e12a39c40b0ac5418e25687829f0f06041204f8580e6480a028c0511f0e018402f8f849f0f01447cd805d1f0d0146028805300aa418a0aac1ad02a94e761ec939c925717f44955471807250fc8e79274a8df0354013546d8c4605ea9b0c7850efe09dc9b053ef80da4fbaa35c349104951a62cb8824a8cf01bc9c054658e2619f29dac48f27690db6153836d26c5518e41f88bca8c3182c1ed8928a54f01b4953545f8c2e1f7c92c53378ba24cdaa27c60b289d517626f91eca8b71cec140540b8c160134a0554598092182414c816ca8af011c1c153b387924ecaa2ac60b009a0e22a29c09b2471514606a847ea89f01341c3544d883e158aa25c3c7125151262fe83dd12514e8602593a09253011c49454478836511645888bca81b070ca0652db8c3a4b6aa1fc287287d510e039920aa88317dc93554338c5250caa1fc5f502ad50f61428b4ea8771c7c1ee867ca873101434954378c5219f2a1ac2770585503e1d5940ea8670f4415254318c6e0642a17c931011550b602e82ab26c550ae26f939ea853230c46954278c1205b290ac039075e055c90a92aea84b4ff447e54238b8a4802a10c03f011d507e19191aca83b06949d8927d24b1506e01c85f7282e0a14a0cc8991072055aa0bc48926c9505601f9378a82700fc0455411807e084aa07c5f724ca473c9b2540d8c5617fca05c19303224d3c0b654098c1605b2a03c305042950160e28090a8070fa404854018e3e19f21d2c06907494ffe034920aa7fb21840ab53fb807e02229fcc2c505562daa9fbc3d301154fd611a80bca7e708d498444438c2e06ac0bd443d887a154c22152fd8df24c4497c801d25f94c4631180610df24c440bd53f18d721c929f7c23d27db18c48fa52a7847a4a9a253c34105851276253849ca6bb017c9ae520f8c6a0af490753eb80ce4caa9f4c33706a54f9e2d3882b11c54f9613b829aa7c718d40c853e183da17829efc6010fe14f7647e864ca7b712d41c452df8c2a17a496f53d9a39619329ebc1a111e94f560d0931aa12318b484853d38eea12da9e8c4b701f14f3e03480888e2b1c5493853cd8bf6189c3f0867aa79716642dd53c98b3215f42dd53c786860c3a9e2c57f10154f0e31791ec9137017444d53c18af612e29dfc57d08714ef62f487df02f94eee07780daa773179c3ed8652a76f04f46b053b58be64d929d9c4ab070d4ec610e817aa75f17f41c253ad84ee0a729d5c1d101214ea6020806901154bd615592f4a74f07249d2c06701194cf631387e126794bae9758396920312e42ae843a8caf071403392b68cab20dc48045bd8cae16f432a53a391f619329d0c4b5230d4e7e0349202a4871f54921539d80d249fa9cbc7c50f7e0d049b8c59f02754da620380a0a68b1f9c25f53338136108c91c531da5fe17a401b88fd23b24d9298ac059043a185c0bd52ff8bd2194297ad28d25ab4ba497c52d38fe21cdc3f748a191424a32965c5e70fb6195a961c6030709498633687e50fce1d0c2f05091a37e1efa846d1bd24c1) (q (ReplayFast.packedGroup 6 0x5af612f8090925b167c1a4892cad77004c07a56b9862a200ab5bc7bb1051385e05b8e16ad6b1adcadf56b39fd602fc80b56b184ee4d3c19f87ff2bd55abe31687c8abd30c8caf4829aad5b056c1368212ad570c4c128832d0ae659ac095538fa4a21b8c9c756a9915a53d2b53d66b2b615a968ce80f6accb028c10b492d925a5994b0a56a386925a862cf94bd125a5852b4fc0a922c548ee35a923aad3b0c4cad854998b265262b4dc6770fe15a662a8855d08815a5e3398722acb7053cb2d5695979e53f45d15693900a46ecadb5691a2ea21542bc95b7100a028c34a941ea997153ca65568f8ffe07a4187568d864605a43b9829cad171e2ca35568986460c3c14d816725255a1e0b4877305415a163a294acad07028c913568184f24642b3fc579063659e4095534781764d1ab3ed0bd055641eab3dd399027559e68dd9188acef115c35c8720aceb02c49b853f188ae4fc2b39c167252d59c60b48216acdf01c40c8566d815222c4a7a566b90e60d32b34c3730879599e3438210925b0654496806d26e14ca62e29328accb4fbc496966380e204eab30c04301e9462e8c582a0a7c30c2417f93e0acbf0c2417f829ca68f02e4013474384f61d0a57dd34727692be657c8afb0bc148de13d8765246d59763a29188acb709e401356598dda1bbc1a387fb2caf0c8c8c891af04f61782b2ac58106e657dc25b56538e8a0a8ab07c7b92c1d5946b11800b008247b41fb564f84865924123564d808e0fe29f0d1af27c20c3ab25cd25016e301ab24c06d0325591e03e80caac8b1c4492856438ce21ca2b20c27b061d58fe1bc877d0c1958f62e485c50f8958eeaf482a2ac730c3c8d7963783d21782b1ad5b1174558ce8ce9292ac634de49b8562f91f649a499c562d808e0e22b15c01d022158a612b82511681589e39e85e0ac4b05c4859562387f20fbc03491ecac43019c0c6561f80c64dc2b0ec3730871586e4468152ac3351acac09250ac2f1b14b0ac59f1041584e37785e0ac230944910560f8f661782b06c0b70195582e23b84b6a87307a4a1c55ed8a6a57b2b04d18901ba1d1425e560790aa56c2b02c8db11ad580e05b8cb6ac031bb4a1c55ff8f5251aaafec843069957ee1a0830eabf30c8c0ad826d2b7a0a8aafbc55d087153f634e94fcabeb09b4add55f384ce1b9439155f183ca45b2af7c3750c1957b61b984bcabd71784af0818b058157a61848216abcf0a3c10b55e58e96225aaf1c213042e079413955e18f461eb42f044a784ee129aaefc15b03b95776191826302d2079410846e58dca1ba42f0541d8c2e507291ac7f724694bae1d792eaa7b30efc9ec52e98c464ba290ac5f724294ef61dc93bca5bf0ebc96f54d3866a534aae0c5892b814e2e308938aab3f179cacf559d8bea5672abec0552af9525618b9494a8bf06a4a2f54ad864652b2a1dc5fd2875505e01b9416a76301649d8447386ba11ca0f1c14503c5576612f95d8a9070ccca4155bf864a56faadbc31b2b6d56b603495aca88300e4a20471b838e1c6aa36c06128d9536e2b894da925718a449555db87764bea9dac0372769483e270920ea767012c9d95315834a4c5295dc361257523de02f88f6a7b7181c9ed529980ea4a621cac33d247a0e5441255d9868e1bbc0c191c2abaf15a42d455d58ada0c5c28f85a723a65512ae9d2132626083aa54c31b0af221548ba812b29524622ae8c57101ce0c6c09555cf83024a92a41c591290557362cb83431049572e2be84590b7556c62bb95b0ab931dd425d55c7ab8e17843fe827b2321571e0c186e9238557162c4856d0b4d1bae3759250ab873a2c2b150df8b4e437c40d55c189fa46627c3c33f1f0d51ae2cf946aab7f1dbc40655bd86120bf40ad8210a94b090c1238099294952461919491053956ee191815b292252b2adcc315291156de2bc812cab6b02a46aa55b38d8248eaad8c0a902594c363d2930ca71f0d242cf9251104a1b9c986537186924dc2219c067271d108621084330ac54bae30a802d0bd256c495785190a1e4bac9b255b1805a23f447d91d924d24d94ad7c5032ac51b7e34286de8887014c22153d98bd24bec3ec93d8ab5b0f4cabd53db80964f6a9c5c5e5271556ae1f293feab53019c0e4892eab4f00e42fb9364a77b06a49de55a580ca4872974d35d25d250b2ad1cb4504a22e12ad0c62f0de14b6630092d8ab3f184c3e68652ab3b0a2c0ab559b8a5e1fbaaccc00b2401565e1b983f8891b12340bd5595855605f2ac9c4290d8556362fb958c91430184450558d8072563249bc061126d564601c85f724c9563e35c80aea51f006c947558da4d6473c932555f87ba557a450c6231141562e2f4926aab130f1caaf5587878e56128f5d1eb100956162149212a68f20d49a3471b8e3618acab855838e3617e4a1b55818c5a1bd2abfc03d01e955f61d8928aaaf700ec0465579807602baabbc57906362012a18c075286155d62bc8804aae706841558b32aae317e433e556f8f4e13baaadc60300820f7caad556d879a519a980c687260155ae0e1867aaad31d8440755678c4a1bc2449c061112555960258788aac701541cb55618d0e4a0aaafc6032ab5557630183db2ab710a41c255598eda203aaabc2ad1359555602992daaaa718ac0c8555189ba0b0aa05c67507e523a62c1832511d11ac631b80752815) (ReplayFast.packedGroup 6 0x241c47f56bb8ae60c4cb52c0e7025558a6a598bb0a9bb018c0338240a91b0c241488210a5531fe4a3592510b3e18b4b524c1bac522e041278c1a85530c8c154923784d65b7a70bd48d06a5350e7d490b3033a424a697c0e72a390aa619182a906723496130835298af174c2ec86f085530aa41918c57067a0d4c47495b3049a34945a08bbb1a5e2e8a692c2a918ae5c0c4748323067a0d4c3fc946b235e349413b968f1a86583c009802501e9349669287f906460cf48d7859f2e0623a41a9876f2b7e5bf491b81ff04f20e54b5d82a098af315c5a082a9064656cc5d196e1049a23a45dd8d2f8ade02a407381291a2f216442596f90191315e19d96e104de0aa43fc832311d25c0c68b82772dfa0c3c6a181ef1a82315c13b8323053a385ca6e9701026234ba70bc27705825b0c098810d267a34be03e82ed1c2e34ba62bc2ed18ad345e68b8d249a870c8c18781ef05353506995803d002e03d2692c2d91a85345e1549703064656cc47487f9235e09343b795bf2dfa203c35681ff04f609e42a785650542037407a800d0026002c2f097071a4a1fa43d58111027602c403e82d90196345c42488552df5349632f862508ce02f416c8d4125523492b83c2d9180d5c162ce810b02755c0e19187790d7a2032b80c62b0cf55bf6191876f2b7e07fc14e56fb815204a2b7ac31b2b615bce18d918e855304fc19d82a8ade311ec3d087650e850aa6154813eadd70fac04856e7875e3ed2b48c31b2d215b0e13b82be85530aa4130964aac3f0194b0f56538636594ab59c0a32de95a4e18d85792d255a8e08b8f82ad2b59e4adb5689ad663ea2ac7d58f041d5976499917329050aa609f82a92c970c8c1a9558da2fa06e473a517d9cd606f47814f798c4e20a26a1c2ed1a853dd6184820e9a5f3dd40d98f7896073d5c0d98ee286633d5c0de8e7e85535b9c1548d2f066209dc15496e716065bcc19194dd021248ac8be54dd84ee0c8c16186350322005c005806d0276156c2ce830f03de597c14d873701ea1dd43df522f8af25744073922ea2fb01f47e78e7f03660c3c0f78f94a05318d4036819096072d040b7824d16062f54697d46b24a247dc953937096070cd48be8bb086630aa4b73818f0c565404b10816f049a5a8c1988b0305b2592a581cf7b037a40a2198cb4116da2f545d8833122f925b631387c092d70c6c8c7885d29b912ce23f8562855304fc13796e716060aa413b82c1057e03f40848103021a5b0c09a8d2f12d625b419182772d1e0b0458187fb0f721ecc8d7830f03de0a6c14e80dd0e8a12cc3be82ed2b1912ce3bf85e109664672ac6ce411c5e15e4ae8922fa96a547281ad0352ded25b6191896d061e07bc14e96f7267a40d60d481a71f9d25b673f81a71df125ae19182772d1e25c44b68b41178a2f44287896b295210344a2884f200e2f543fd960f061e5a240b4929301ba0a740258127245e43fc03f958d2145401e19a94b09a5f09dc15f96c305821e2c191968f2dd65a3469790352bc2401c4cd5035a35e01f473f5007961a2b8c19a85912de134be4b8896d2bc10aa6b7382a9180e0b645a0496b863658d48dd9694855334bcb7382a916da01f4191896b1f1a3e8c73f811503363e0c7ca81ef051f0a3c187496b96da01f4098964b1ef50aa669796e716060b6416e8bd1055204c44b596f901a23dec03f81251726409c29785350222002c92a496badf23dec08f9006855359741548fa302324192154c31b12de25ac19887f502ea0ab415482ab21123e34843807f023e04945c9918f20fe214c29a87e510fa2eec84081e10eae1d2c8b593b89a5f5becb738091027e2c0c16c831b0af20bb46a190352d8601949bc939904f24cac0888167008257a429782a10d2a550c3a288072dfe34ba81ac26f1a825bf46a386cb2e02018c9959035206e04548325701ac965c0281ac0892656059c0cd9034ae031bdc8155035a0c2045481a56fd86461fec2cf946b26e246bc0318089264a4cac00981672bd20a84300873707295beeb738b0316da5becb7c970116da5bf4832900d022a018c9959036ae030194b809378adfb5bf403180892e034cacb2e8167054159763ba965d17765bfe49e88412ba15bf61559008adf70b745e856f9816e2ec2b61c32300ca5b0c04456f79f4606c4847517dad9245f4a4c56f5908256dab79c32326ea5b0e0b396c2ade3206ca548944a503018c94056efa0fe5bb608c8fccadd709dcb74c7a905815b9e135813eadcb019408856e381961c244268918a56f01c495b56d586720d4a72bc1692921394e0328d9580c604ea242c06509092c0eb6a8d952dc62c0a62cc06703252c0e19d8bd3160e2c0c191835304c209bc62c8e5300fa5b9413b968f2dce395c36582ed1caa5a34af082c30582042408192b71fa63d8c9959688adcf57fc1768e54adcb2f4c16c8d44adc75b546ca826b2dc30c8cb6fc33b06a55b7600a80aeadb7215409456d983ba0754951c06725454fb603393ecadaf00f415056d5869604fab69c59129a55b4603e8fa8ad9f0d148c855dd8d6657728ccc50323315b3607e813aad931b6cb6456cb8f5e043416153a391de4e8ab64c0b704595ac613b968d269e1ff4b5856c7867e0794191815b030208448e196c58e1a0752b29d18f23120374b2956c3807a0a6ab60c2e905aa2db2b5fd2870eb9)))) (q (q (ReplayFast.packedGroup 6 0x65c0a857f784fa573abfac315247d5fce18a8804afe31e8423d84eea4e718cc93957ef807e498abf6c0e92a395fae1f49330900f1b6ca5343198632201a970c5d125c15fa60e487eeafcf1ebc29487eaab670c9cad95569864e55a2bf2c6c52fad5e1e193830ea31f5e1c8c757e382be084abd8c58108825ec421f57df82be0752bedc6050d855f2e04e840aac6b0d243fd91af2c6a476aa2dd45b2f83007400b80bc82a3054409f57b186e61192b14c26123c52db634a970682a358a40a882a92f0215942c18bb117762d64bc180ed10ae230c5b695ff249a2f445e287552a395e0618f833d0ff646bca8196358d5a4aa2718c7551c6149061c6807f1f6d351e34a821297630c7c13597129683057c35f821290f70c6cbc0428d808603ca0a8c151027d09d63a0847d050105460a88b4117aa0aa466e97c1059e351a0a8cb412f965f6c1548b592fbe2e045d8815105c62f420a8d7df17021fe41a2832703ca0c3c13a82a916b20c5c3fb85932f625f845d196350aee02a41fe885310b2215c43f88b110f653d420b8695248208445dd815101da120c14657b1849a098cbd857e1864e1b04a1391a6afbf09841a297dd864e0d4abedd7cb2c520aa45ac82e1170158a6be5962917a55f6613f82c0afaf097c0c0833f238537ae0548deaafab02a465457d3a0464354be8c0c31f8d5f3e12e923eaf9b09748b357cbaf6a04fabe4cfc720a2044c83d57c78baa176c37857c5803a003c05757c3803a02babe0c31f04be4fa2706c5910b263832bdfc6770a6a565a064c2550191207e2c8881eaf7b0944b53c3132d4d5e468c7918901ba5e42bddd7832376536a47fc8ff0d415dd6bbd89449a2f05240a581d4968304fc18f833b06a65ed45a097bb17a609341548b59062e0c7cad98ba32c6a02a468b55598b065562b14d6292ee95eee15497b516b22db4b14d7b52c515ee60ae80ad04255ede13593e8af6b09ac8f1c33b23c55ece19093e8af63459c5e756b78b0a5adabd7c4572f5b19d43954cb7990e32dc66b57ab8d92205abd4c7370f815e9e2bb94f484cb0ce413257a58642203ab5bc6bb0ed6202a3a9c3432d6d1d263a487530b855e8e31485e0af4300343c4579f88d6124abcec76d10155e6e00580bcae2f0d04b8b57998b06540abcbc3212dbd5e36bc68f86af231d14b92578d8612573abbdc31b2ef5468e8d19788aa2b06049ca978d2a295e3e17e82ff2b9e5e360988f86aeff01fc09340eb8a6a1fc2070c0e101d620da7b6c38d1ed958a62bc82a916b25254429885d22e624fcbc6826104de2d045e788dd17a257fc5ea83352c5108b6116977f2cdb0cdc692c31f1a49580eb36893a97e3084402288198bfe05b2260c27f0ec64a5217ac6950e5508b6bbf833705525e64bc797912efe0aa4bcb977f045a0b94154978b0636335c66e86cb05ea463c08a96030dee40ac098908485eb0cd4365885310ba45cc49f96d310324624666878b0e8a5c5c08684c1262e1fa2116c2a917e108a611682f504515e66137978eaf2f57fcbc557958d2a10f2b34c4572cd15e4eba7855d249d5e461728cdaa347217449f91a2af1f5dfcbc6c33723c55e2e17282ed19b11dc63b887632c255e262bc9494ac9318acb24578785164622bc2c7710fe15e0e18b857301da04aa8dcc31b0af221548ba91b8af035bd48dd94fca37356dc8dc8804aeff5de4bbac2a92ee95df619994b2996f459c65b5409809a5022bbdc85522ea463c1449188adab09a4b6a577985520b641728c72aeef17ec3c0577596b22db61678b6caee724f44209494aee3003c00b808897e30b945f8576f8ee21782a13c21504220114a13576d803e0044057475f86ca0d7c25b475b8ebe16fc3ad576b865e52cab09c6ed2c255da62f58156aecf002c07a5765853e012414e5763864a1dec2c18812aec300ec219575f8f2246d2baec07f01955d6e2c084410aba12fabacc1a91f455d5e1cd83f6ad835d5cb608cf4aeaf0b64b608b80aeab17fc2fd82a0aea7175c2e787c4aea3149c23a974f86e647c2a73c10929cd5d360a6814b048520a62cd8828ae97060c122481f8f36207aba4c23725495d1e23a85272e8b16041b984b6ae8704240818026ae835cf40388240ae7f0ce4b2556418ffa5902b9ec247048218c40c9521b864a53ba809c58124353fa67d29013017e3fa2712c5191c495b3605896ccae771d1c4775739ac3e022ab9bc7370d061dfab9ac8cf09a55cce23e8562ac1b01fcb0657318e8a0374a8e56cb86825b2a54aca95152e009ab97c5910f36520c281846b02025362a7bc34329ed5cb63a287f0a4af04d492b572b86820b02b94c335016e1b6c2c983fd28f157ee13b95faaa0f164ca8357278ce2566aa72c5850d6a204a0bac32f069905ce0ba817329c95c96294917aae47018c04457218b3a04eab8fc58f124e2324227854b09ad5c7633887f0a31b46341a6571b81523f6a8bfc6cb066a45fca6944398b0210e2b8cc85710a2049a4b5c0e712d55c5e2ce810d02755c5631987c0929721044a55713867a0d4ab88c1b3215d5c3e13b96c320520b0ab86c55f0aaa12e2b85c59f23393de63128f78ae1302dc06442a9855204fab83c1e504be0842a4ec255066a1b2ca4e56fda2c20332b52c5732d495b76992803b2db95be60299362ac6704d408481032c65524e2c9949291ff) (q (ReplayFast.packedGroup 6 0x17fc3359522a14f429c0cd90c2aa47548c0488fd0aa4706c4853548f825e19b42ff866b0fca0244a20d0a303623f32097c13d025d473e00b9766a1072e8c7e64e17863e385a7c8c091174704947d983ad08bb04747de934b1f1904be31d87e50fc219ac2ff86650bf217f4336845d1746178c7c8908302a20c7c70b856b049a0984a9180a3309a160425e84b701ba155c23a91cf0b1216a418d91d3025d473e59f831b025e216448a87090d8a1b2c91e8bcca107103487f9149210643fc3ac90a3081a00e40ab886524225104895915181223f32895c3b121eb046488c934b20fd3e463f287e10cd617fc33285f90bfa19b422e8ba30bc62e545e78f9121ea2ef48a4875916b60c74c1e8353275661aa87acb95179e3e4487f840d0902420e8519149007250fc7e1d1cf06e13e462888505177a61945e34ba39f222e8c5ca8fc3179d2e8e5d1869d228a1a748a890a7220a51c41d6911f269604748414ba397162e8c7e1c51d08ce44ba7c8cf91172a2e2c34e9145220a429ca3891509f2302447c8807f1f9a145c2868b9f22562e827c8cf9106d2145c87f4f919f2243fc7e5869d08c243d27c8cf9107763f0c34e8fcb977a14342bd84b708ea2f1a7e1c09108c23f0a7c8c09130d511763f085f930c219b42fe86650bfe19ac3f287cb17325b6c5d4845d291e024403f8f911f9661bc7d7548fb0c2145c2868bc1179644ae2bd948e88bb61845cc8bd30a3a61845d48b990f96117484f912b21e261be14383692b22619e943875aadb719b433587e10bf261845cc86650bfa1f9409e8bd330ce5b6c5e08581097a12dc06e855d08ea11045e580a30b1261b62b6952daa5a04a2b6dd86117a6159c5cc9867176a11942c5843d225643c42d280a3091e5b6c471586b80fe3f32c34c57d25ce16eac33c5050a222f2c5e098658b02523ac31d09d075a425ac30c321101920ee2b38589107654728bdc57b0a4a45eab1dc32302b658ea8e8c5790b4647448c4579591c621548ba95b72aee028cbca5351aa9a1b0c3ff9350b0bf1c1c48a88e6b0bb147c2d5585b864248eac2cc34b3011615e31483a09273536c3ac8938b0ab0c5c095555380da554ac29c33521bd5bee2bb96faad8f098cb6352eb80aa4baa116c327045938362c68e0cac0307b4b005499866a5262acec0352b39551618b954490d3018443452fd80d64bf2a52d74d29494fe607e93f8a4c3198493051eb8ad647aaa74c07329d161461bd93bb004d395e2fd8e56b09f1ebc27754b78b1a52dc2d350d189be4342a37c7750ebe550c9e9946f0979613628e8515171d612e31987c8a727052c9c958398bfa60e2c24c8552ba1611e3038388b08b12a414f584390aa56dc05183233083085418494a8a2e352a4adb830922e160067f480c301823dbab16c8e30b51434603983a6a03f18dc2f04437a03e43420dac4372c5906760da819d217558beb17938a8c1b1dcc0b4860ca03f600480f5833a1f63ebcc198fc8b033606425f583f8aba154c25d54b7a96e2382c1ec30305f60a7206ac0d501e960d60a49834ace70c8c1089673042956361979234a2fb56348be53e380da4f8a9ddc479277560ee1de90f0ab1b06dcac6582da2fa60b24aac95d04a225527cfc3650bba174c3e084ee9f2f3e7c7cb5839808e0e1ac1bc58d0b5160c6189812ca1f760c487d83b1222960d60a68210b0670ebc7db5831876e0ef4874582d9dfa39ac781982d1df560be18a8174b05b015496f53e3aa024f8ca1a582ba4260e044188607054142b67d281a7215960a62fd85ff0539609e2fe8386b04b1e443cd8d8eb04702a46b95821865e4632c0fc5150a1238aac0ed1d110055236191948ca1bf163486f4f9f837206dc0d08f9eb03709e4185827b0965606690982a0b02f0e1400885e0a77709e49dd44a5a4261292c0ac77d0539604e28f85090a3a3702252c4b9053212da24dc4a509356046c088257049e3042c08cb3704a22ddab1cc3232c71603e8869127076e3efab16c6032c59603617d829ab01701a4a1053c78ff609dc9e350af8a3e14745cb4fa786120bfc1514f979f4e42bc0de8f969f4f069c0d48fa6b013168409f580181863efabffc5d10b8a1dfa8c6c315231a5ae2bfcc1a528d95f5628f85151b0d5e761958c0aaf37142428f85151c515dbe28e83c180fe0f02b15c0152c551d8e3b1976eaf3317742e58784aaeb160cbce5161a2c204ea6a3c31b10aa45d4adb95750146351abc5c57729295de60518440ac4f18243c04e31ac4e38c466d56278ea26002816d0270fba40b28b0c0d7061d33761a495ff2a32044206bc2b701ad330e01d9296996f0034bcd4ca98b36209a3b5d19d2c4e158a0a8c1512f1508b635e876b1019054611695ff2ef2054206bc0d712331cfc14048078b2602dc403484d8b06476a385c583096d08b611697f917aa0aa41728cdc845b0aa4bff8cd72ff22d6411682a92b6632a412d870b190e0cbcb53470b855256cc65485772faa096c8b08cd900fa0334424884d10aa2464b7d870b01ce1a54bcc8cc2845b0aa4bff8cdb19ae5fe45ac825b063632dc154822d16b1458615495b319520c7caac8cc30ade5f5403e80e7019a4584094580781525bf4ad85805833e3f0240fc333103d600e2ce92d6b0031d3c661578b82a20aa4bc557ff85ca0542bfec3212ab15fee11390b2aff3) (ReplayFast.packedGroup 6 0x526c8fc87af1f460914ab941558f961f9431387e1025e36ec0aa83ab08ba43d47e6445d875604bc3e587e50c4e1f846dd8155024a1172484c11d1f1905561d5867d0dfa42dc1af8387070a120420690c3076a3f547e394492abe50ec3898f731fa23ea47e985ed0d0a1a84484890b123e20e40aa8f950292206414183230eba08543969636a18742dc7e6912f289250ec7fe80c521b942de85b8fcd076243fa85bc3ad076a3eca855d12f07160562805d86321453f2e202843e92af25644ad82cb12ad3f0e0cd90b29b770eac0484cc9ae4a0e825e7d35709b113fe1f584fe8c37188c94444ff83a250020acd0f9075a444a097c66d30de00c62fe87e5006243fc3f280311f9a1f943358f93225600c60188f93179e17f42fc85ff0bc61f843e5812f024a05647ea8f950072121c1439867287d05662fe81251f6504be0978fd107764412097c1250d3a3e547ea8fb3090e564401c8fc280633e4c33685fd0bfe19ac31387e5006236eca2083bb075a61d47ca87af03365bdc7de8075032500c63f287e10bf217f4097803121fe0d5c5e7866d0bfe178c31390a3229245140a081ad033600e4143869d0d2e437485f81590cae316442f8865228e1ebc908939d06e244643a580578c3623ba018c66d0bfa17fc33585e30fc2189c27f9109212e61ec0d6819b219242d498b97610cae47dc62c90191fde441c83587af00ae00c49ce815921de217c26484470c3649a41cc44ff825e2f3c27f869d1f2619b42fe85ff0cd6178c3f086270fca0eb4bb38cc90f5e3164c3590c7211e4d2c03495ad28664e047e58fe52016418402e90a900660aac113861d06e246ac0bf4cc9875a178c9ce926d291e448a27fcf930cda17f42fc85ff0c4e441485383ad00ce064c88f87af273904bec3884ff045a3e4c09785ff0fca510416c850d1b221ebc67d44ff8fca1f8433585ff0bfa3e4c1168cc9218645547e582df05a6066c27f803d274e61e485f44ff9f2617f43f087e52eaa31e43d78cd309fe43fc8a4848f20a933263f287e10bfe17f47c985e30f9642dc3f287e10cd63e4c11687cb22aa17f42ff85e32156618c664803d274e066cc3c4cc98bfa5d5425e82df1991455633593fea157428c87f914900720a1c85550b79b7651041dd8f951faa00e416f90ab8eb64a1c0ac509b80d248327e5d0972156121c8514f93825e19ac7c98fcb045a358a7e5cf930cda19ac7e5822d17313f2e33585f90cda3e4c16f8fcb2b7e0ba45cc4fcb845a327a7c9cbcf025e19b42fc86650bfe19ac3f08f931f96426c85b8b4f05a631a285bd09b0fc219ac2ff86650bf219b40978bcf1f263f2c16f82cb16c9426e5e787e10cd617fc33285f90cda04bc7c98fcb0f161ebc3d490b721360b7c5cd509b8f161f8433585ff0bf219b45e78665025e3e4c7e587af0f5242dc84d82df1721426e3f0866b0bfe19942fc866d025e2f3c7c98fcb0f161ebc3d4909b216f32845a78c9704b23e4284dc5912eea537a7e5cc7d1f961ea46b28d57237a1b24854828722a93f2e5bb8c7d059a33aa7c9cf93310a33ac16c8b769f273e4c16a82e90f162d943d787a917223e445cd4fbb9f761ebc3d48dc49f7734143d38d0e9f4313f4ae24f93849a52427c8c32f0b225424c174bcf825e19b4332866b179e2e541748d5e979f3e443f287e10cd617fc33285fd0cda04bc7c990ff179e3e84174954309fe36327d0c7e50fc217fc33285fd0cda04bc3358f911f2643fc5e787af1f42145caa14fa185a6620a5e7cb83179e2f1c3d782d516dd2f3e27f85051f962f3a7c9c5ff0fc23e44150866b0bfa19b4c43988126fa0eb41dd848721363eec7c9987503361ebc8eb8fa0a1374d0c0338069216e066c84d537db1023e443f287e10bfe1994336812f0c4e622c13b829d060260f485181ad26fa4372c45d0a32882066c62c90beb103621c3f2866b0a2e6204c44d12b1f9962063368665025e2e0c3f085ff1f2260f4150866b007a0b54c409882b10f1f943f0866b0bfe19942fe866d025e3e44aa182d53106621613b968cb1070ba45b75543b07a2e0c6c2954301060b6467b87af1b1a14347e69881811e019403396c29f231994336812f1f223224c3fc2e916b561f642a96f29f230b947c8587b850e425a936c5fd0bfe428c84b986307764e747ca4f918cda199409782e11705119e2bd84b6825f1f943f0866b0bfe17e4336812f08ce49b40408f9122a161e685c83ad21693e4633585ff0bfa19b409787e10bf2119c7c8926d9c2e0d44c3082e505b2327c9d68d0c88cf1f943f0866b0bfe17f4336812f08ce0244861d4411b76121c7ea81b12155119e861812f0bfa19942ff866b0fc21f94c3884669b7749b47d94467a882119c6dd5875b0ea61de0cd8f94b0eb5bdc7d99299075a3ef2233c467174636fc2849083827a0542233c7af08ea12dc2bd858102a2119c841851d225d420e16c8d089b7736ec0409082b0e715742a984b68aaf155c2dd58718cda61be3358090a18f00e40cd986f218e2194243921106e161be0ac819b050e431ac35d863033642e2c32c581096d523e01c8487050e5b6a936c1b1212d430ea47812f0cda17f42ff866b0bc61f8486180911f221a7403e8fb31f2a3f5401c848706d60b949365767a13e43e489f95230072121cb6dd26d06e1548e84f8287227d430e097866d0bf2))) (q (ReplayFast.packedGroup 6 0x481494388fd23b21be43ff85610ab615540a48001291e016c1b08633058e49cc9b7860929363bb477392751de9526e98a81311d423a6c93a8ea880b7065c0e081cb27fe481437c805b0262526a02dc1c11dd2016ca77c1311d2d523e0cb81c103964ffc90286f9291e04c4a4d8ee900b63a5aa4dd31500c23a72a48ceeb00c23c8aa47c131291e065c0e081cb27fe481437c803f29224c541568eaaa9233bac1e99262a91f0c2c18381c10582065c0e593ff240a1be43ff830d0ff604c4120948f29224c5410f943b1d4d52463ff87fb1d2e0884a1d8ef2a91f065c0bc8bfd28bf0f4c775543b8c5e1bea902c6f9060e0c2c772861711363b34a1d88fd23b2517c1608f0b055a4a4497c817900b23bf474c920528570f5ca1552059e161f543fd8f01240a3bec1e6956d1a1e3c1c36d8d00a40b000401f836f240a49d475984811e120a643e3545f8df2226c766926928be3bf49a583d31dfd517e44d8ecd0ff651b497c861b04360a9c26192e31e0e24dca20c1311d3150ee44d8ecd0c2e1feca2093b91e163c24a1d8f01058e1f8c2708efd09d61f0a9ffc1cb0382073c0cb87f9112223ec9ff8f031dca185c9dc8f090c125104785943b1e024b443f18efb23c217a42409365095a00dc759543b8c2e517c3ef8efb25ca50ec78254418c2e1f5432992e50bd23c1477d943baab63bfaa00c13104814ffe0e781970382072c47d92871ead4df631686faa6df1ffc3fe814906be182c2f0535784361bea943c03f0ffe15843fe855b0aaa052494383612596182c93985e10c1e18bc8fd93b926ae1f7c3ea8f4b25a23d929abd2311eb2562479d52cb86c21ffc2b087fd0ab615540a492cb24e61784307862f26ae3c6478e87d524614d5e2f493530ca61f547b052e99eb24d4c78b52cb8c0a182497486171de23bd438292caa5d347ec9dc8f5aa50f00fc3ff87fb250e4ba49ce937d04364ffc773935725fe18b49b753ff9e665fe4437889f0c36130c79080610ff617a497f900b12861bf43e590911ed14df69be939d8c2a185c774537d8ffe1fec9be862d0de61bf497f8f20a6fb3da43fd87d50b7a1bf437b53579dd23b9c77b87d520154ba601f87ff0ffa05241af860b0bc2183c31692e923f63bc4aad8eeaa5d34ba48fd935726363ca4aad8f22a6af454caad8f3ea5d347ec9dc928907c64b441c28f5b08523cf2943c30d060e090c9438ee91e561874918935327721f7c7878f2d25a23c92943cf630c2a48c438193530ca2178c2f285e71e421f2c381928700c2087c96d886f113e186c26187df25120f8c9688385184e3cf422c853ea5133d14aad8f34a50f3bd43ef92d11dd9228610f88a0a4db49a437c93151de64ce477451ab9e4e3c541d88e74a32317a42f38f1aa2ab513c22a9454a257188c0cc93b1111a5642246c1a500c2123287ac067007e070404650b790ba5bd284dc60722f5402e2f483af255d400e312863103ad3f9e30b86529fcb017c2688398891b185c2464fa18d9648d27c9c6b90e4d332618f91b897471a047c986270cf9242e192857f29dd218e07396f323a63e822e0c33d104913a601685ef26c912c62fb96da89430fa4abd415583364ba20a9c32323225a3c37a41358fca0eac0aa813502a612840e490bf30f24d2c08e9064894304d41d587e51746622487f445da16e242c7de41538fca1f840aa813502a611741d58ba3023a048c8359377208111763f287e102aa19cc09a8153032e0eac1dd83ad08ba4d2c8558fbd2246073c2f98487201600e4a1f886524220dc4206846088bb1f943f08155026a054c1d584a108ba073c5d144a18fca1f840aa813502a60eb41dd9123227e426c7ea445d8fca1f840aa813502a60eb422e811d20dd11763e587e50fc2055409a8153090e17cc1dd819708ba00e4143943f023a217c431907b1f1a1be448f943303a21d7480490670b824ec222ec3ab0c4e4e147ca4153875643fc8a4912f3112065c0e781d12146437401c943f10be1be40a9934b2232188c9d884278262409a0a9d43f10be1be483f88f50556017488c8177286608742584135826a0eac3f2815321ea0104897811d24c641ea0a9c7e5026a0eac9a5907b2b560474b76413586be0eac0978627289204d418087fd061a1ffc2f09817029210a410b4135875604d40a981350756189cacc415382a604bc3f08627070e0e14213841f255a33220a9c4e9293504d6a248155032e0eac09787e10fca117409a8041039e12848018ff31fca3f9c14385f502a6217c37c88f524c63f8a250c13502aa074402083ab0fca44ac86e811d094144ae931808b00c60304258d027023a4022250d26320cd04d63f2812f0756431c0258387070a1284258841f22563f3473f811d0ac604d47c6512b824a04647a7907f026a158a275c2a725f111761d581c9218e012c1c38385094212c420f84eb1f9a39fc08e856308ba3e32275c12502323d3c83f856308bb13ac48b41558fca055422e804b0082431a87acfc7225e0ed488950c7a18e3f340918f82a18f049408f9054a1875bdc0d3987688bb0554005862707561f9422e9201215742ac889445d82aa04bc31383ab0cfa1c6438f845d007650426ddc285050e417222ec6270756055400587e5216e1174900890ba1de0eec88c445d825e189c33e87130e3e3ef4a198fd31f523dec110934b1f1a) (q (ReplayFast.packedGroup 6 0x39d473383af022a39b473284ab289d088e799825f044508962f286ff0c9d088e3fd87c30f96065c30793630df223ec0e6824d00023b8411186fd044a046473a900b0766193c73688f11ce21794026955d1ced089600081970b7a046473a42238ff6088c1d592f5044a3024607865d8d923d8a112c7fb0cba353436682248cbb1b6c11242239d2e088c112c1191cf1088e3fd8227044608947f2865d1a1d3f9636595071a4d3a5e32e8bfc91e33d0c1db8e728cbb3d5c1db8e7e80b70c2c18382bf0002065c2ad855f0292076c2ff805b11e2183c330865d0cc6189431484f91ed20144186830704860c2c15f92051d2e301c7f2936d1d953f963fd82ad11f2343c6848fe50d963b6a902c30d060e090c3fd8efd1dd23cac156821f1fc93a5e186830704861fec74b8ecb1de60abc2688fe51a7e1b2c69c4e978ff64a44156886f113e3a5c76d8fe5043e3b327f2cc0b180a1e3c6074e97855a1fec2688fe51a7634fc69c81150fae1b2476192f71e8d301e7998a019e420ec473f48f182920c2c18382bf0002076c2ff805b0ffe1ff42ad855f26de17841b084f91d2e48143f38677180e485c9438f3314020ec47678f1b09a223c2500ce67055a134450052879cfa3cbc1d88f1ca42f39a477483b11dcd48161858307057e3be42ad855f06c213e43fd8f69055a3aae50d8a010f1e284274bc36106160c1c15f81971246301c33b855b0abe0d8427c8e971d963ba47768ef7098e0abc5004e9786c2248c2ad855f09f23a5c76f8ed526363b4274bc7fb0556286c5008a110f1e39f408d8f4a980f156c2af836109f20c2c18382bf0ff627bc5368a830f363bdc1558ede9247248c7398f2507623c4a491c9231cda0ed47874923875a0eec737405b8ffe1ff42ad87fb0c4e1f243e085e10fca553a000c1970382072c00083ab1d2e016c4919475180d3a5602c941c980f3a541858307057e0eac01f830d0ffa156c3fd855f273a13c490287c30f92182c1c287cb0c5a090c7558efd1dd23b447958f2505561c0c10f8c09180a3c8c22c8505180d3aae1d98eed1e023d1c94492870e0617949664e9587560b1c90b936f289e12ac74a943b1da13a56163921709564b447558e950fb63b1408a8edc9d2b18b474a8eb3022a3b3274ad39d28561be447d8e94a8574a1c76581151d614a1e03088f51d9a4b6c76d52179e660ebc7904e9d895a1dfa74ace9d0c9d248e02d8e9700020eac0e581c1039e065c2ad855f1d2a4e7427c921712464a1ca158f3307560ebc7678ee711360aac26887d50b7221b408a853911b63ad43ce84ad0e5e3c6aa15cf2f075e3c72491c55b0abe13e4a2792d1090212ac4918edf022a3b1a491c30106160a7c18382bf273a248c7658ee91d623bd415784d1051231c2491c7d5055a50ac76e8eaf1da2179c144872f12464be2a15c7d5113621b446d942b09a250ee08a8eb6a8570ab43fc81151a7a31c43ce874d1d89485e2ad855f09f24e741858307057e0eac90292171e4a513c7748ed11e5e1f7c15584cb022a34ec75b84b50fd94ece30593b2a8270b546cb53ff8faa3da29abc4df1f094a1e79183af1e21485e1d98eed1e023d2c94480610faa4a442f287052599481690283af07663c4a902cf2507723c3a755c5e50bce464479e955b1eb53a763818f629d2f073c7ab4e95800201a41d5941280bf1ffc3fd943a80b700041d597ee8003073c000805b00be3c9a02dc001039e065c9ff86f903823bbc0e58f0300b63b5c93487fb00c2188ca3692f90c364b6c9d8821b054e3aac26192e31ea5017e00081cf032e4ffc37c81c11dde072c781805b1dae1ff43fd805f1d46087402c93b102ee4a4430782a7242e3d5202fc1cf0382072c0008f03032e4ffc37c8eef00b604c476b405b8ffe1fec02e942d05564b6c307817726ae3d4a000d3ff24d21be40e581c1032e0c1c185920500020afc02d8617262a017ca1687fd0ab61fec2af8e9500c63a5c76f8e9d1da213c403087c925b618b476d4e9d8c663b4c1e982a49d2f3b542ad855f0f160ab498d84f302f23b4410f93c31db5017e98a861700be3a5474b8edf055a4be40bc8ed1043e0f5ca338eda9d2f1fec1638ed100c251b430d92db0436130c9718eda80bf185ca16405b83820c2c1838001057e065c0e593ff240a49a401f87fd0ff63b2c02d939d1dd24d7402f88f71dda0e5c77b84c30f9218b49368e9700c63bac1f4808a80b700040e08ecb007e016c03483d70115016e08e8eec8003065c0e081cb27fe481494388fd23b20004307861728be4e72000c1970382072c9ff92050df21ff43fd800100b64c549b182a71d563a74319921789da1f2274ed269032e1be496d9363054e4c542b087fd0ab615543fd855f1d3a1f243168131242d3a76261839702623a72755c19727fe1be494881311d55016e00081970382072c9ff920500b6523ca1594018ffe0c3418387fb0c5a500437d548fa4da53baa15c1c11dd24ffc9348ef725e63bb4bf783e91dd5016e0e0819703964ffc902928711fa476401f83070616016c1608ef70faa517ca478eb128563b9c1e68f8509be048c776542b86de50ac776548f80ca56941cd808aa8bf0c2c18381c100b60b041b0803f0ffe1ff42aa855f02924dbc2f08ee70c12058c77a93b51d62569406884df27a1016ea2f934a8003065c0e081cb27fe) (ReplayFast.packedGroup 6 0xec42aa855f1e5e1f843f28677096e29a47a784871ecd3cbe79083b1032e1ff43fd87bf0f82130c27082a71e523bc696a861a9d6f13843df44b58ffe1ff41b097a286db4a1c25a80010c76076c02880fd032e1fcc1b68eb70c2a01541db8ef1005a17a4975900b25be23f447d811f23b21be4934930524d60e5c240856f08d60ff42c788d3105620f447184d70b4a4c1c7768eb11dd616e402480d1055203e2778c3b70c2a3b9c7788f1d1e5e0edc02a86150ff623ec37c926902f64d8c1cb821b054e130c9718f19126e04c474d4ef1a60e49f49214eb786da12d4000863b03b601440cb81491d6e3b9c78780531de24c1c37c88fb24860efc78883a31e25490e30b8f2fa5ca07fc78b4ef19e1e1ff43fd8f1d1d8a13b4319934b0bc61f241d582a702f93ade1b68051032e17a41de8ef11e5e3adc8ec88fd0ca63f9c9ce83a91ded3ade0cb805106da3bc479783bd24864bf475b8ef5276a3ac275bc3bd0bd21ff43fd805302fa0a9c08f92cd1d6e1384c2552438bd20ef4982848100a2012492a4f2f877a17a4183830b0f16184c160865311fa23ec8ec86f9260e3ba477a80732bb64ed47768eb109be4872778c3bd0bd2065c3fe87f90c123bc4309865311fa23ec8ec86f9260a4c1c24087870532490a778c609077a17a43ff85610ffa156c2aa87f902923bc41b085e124e6183c32988fd23b24c1497e848105321e1a778c3bd0bd21ff43fc8ee91e5e3f9c47e91d9260a04942408ef11e490db625a8051032e1ff43fc87fb02921f2c3ea87db1ece18243bf962709020a64b8688f906da3b141de930511221be497e84e10f861efc153860f0c665be477452fd823e3b1a762c7ff0ac2156c2aa8f1d1e1e0d8493948f98bd23c821b6c051096a1f2c3ed8f670ffa1fe4b1382990c121dfc92183b700aa5c343ea87df032e18543e580fd0fe61fec9ff8f211d9213841b687c2896b4a1c76284b511f24bd63ef87db1e9123e647c92871d8a12d402892cd01a2065c79492f525ba179c0928f48a5bb0edc0928869017e01ac75044b5a59a12d496e52f5800218ec0ed92871d8a15842ad85550abe04940fe95c2a5bb182c3fe87f90f0e0a64966c125023e3af2762cec51df1490e08f8eb09d8b4a1c47c936f0c1601443fe87f9248618b42708ec509523bc63f1877e9d8b4dbc3078197259a3bc41db89371d8a4ee447d92fd023e3a4a762c11f1d894b361db80d10956513c1ed8f3b1e7a24dc2f387db1d3e4a260358868a48723e4943838b26de000431d81db0c723da41db80550ff6490c37e825f0ded4a1e0008e7e91f34dbc307860b06be000431d81db032e1ffc2b0855b060e15543fd830b029223e47348e6f24e618bc1608e7d1cf21f54156920504da07fc6a68e77044a23ec37c81790db6349a7f2c1231cc923e679980010c76076c47c860b06be1ffc2b0855b0aaa05249398ef91ed2014c03f92429e5304947764e97824a3c9247cd36f06ce07fc74b8ee91e52014c2f286ff1e5618b4797894307560efca2788f90956047c75b4e97a6de182c1af87ff0ac2156c2aa814924e618bc74b8f610dfe454a74bd36f0c5e0d9c74b8f591de617940298943077e23e49d98ef1823e3b0a74bc6ff024a3d149d98c2d823e3b02613cc2d0d92309a2dfc7fb18ad016e209926a80a3016c0e680510b7e485c02d80510b7e3a5c7f281ff0faa184c2df8197260e1be447d8225250d3b467758ee71dd2561c7784e9780a2016c2df81971d2e046476d87171da53a5e74b81ff1da21794943c1191db13b463ea86130c9e23ec37c9287260e3b4477952879fca3afe02989429d2f1f5430986fd03fe3afc7788ecb1de61794768865311f649a447b8e969da30edc74bce971dd13afe37e81ff0faa184c02992910df223ec08c8edb1db24b941db8ed11d2f1ffc3fd95a091f33c947898f470c5e4dba2dfc1cd0002065c73a8e691cce1f5475f85bf240a39e43178e6f11f23a5c1d98e728b7f065c95f86f911f621b446d805d055a1f5430b80012486193c1d585bf0bd2179c3ce8e6d1cf6132ca2784a91ce5481637f81ff1ced3afe0cb92bf0df223ec30b80010ffe1ff43fd814926de39b42f4900b0c9e39bc37e83610bc2181473b86ff0de239e2028c05b039a0c2c18382bf0002065c3fe87fb00a23afc73a8e691cce39f430b889b0c661be49b787c90f8223ec73684dd0f9649647394ebf9fca3d543198ebe9eab014c1b087ff0ffa1fec0a4936f0bc2178c3048f55242e4a1c3e484dd24094a1e76f8f650fb65652902c61700a61ff42ad87fb0abe13cc3e087cb2b2a194c7678edd1daa481447e521782323b5a902d1d92bb53d563fe87fb240a3d5478a87c9077613747a152058ffa1fec1df83bd1e3a3c4c111c4dd0f91014602d81cd06160c1c15f8001032e088c9b780512356248c90283b7077a3c3a902c0011d2e39ba028c0510ffa1fec90292171cea39a473e8e6d05561f042f487cb02f9485e08c92058ffa1fec76b8edf1da23b3c9ce87c90f82130c3e5839725ba402a111c001044639a47f2c1191d95088e00082230c5a39f475fc1191dbd088e000805100b607341858307057e18e411182ab1dc1088e30781cd0002065c2ad855f26c621bc44f8223098613c475f8ed1023239ba75fc001072e0eac74b83b71dae46ac08a944f09563afa74bc3ab0002))))) (q (q (q (ReplayFast.packedGroup 6 0x19062ad8361029215543ff85610c1649ccac391531e8a4afc1d18ed88b7f3b4477986850dfe23fc11245bd82fe0d841c583ab0ffe15842ad85550292178c32285e50c863a049398ed11e420004183830b2812513c50d877509520b047a582b1855a2dc2003c17f03860eac0008e751cda5024909944f000e19142f285e70c82190c73b8e7b0d721dd45eb40079ce216f40bf8e6d26de18bc73c855b06c205242aa87ff0ac2182c9398e7d1d0239a41d5860f0002070c73a830d06021fecac38929056208544818905240a1be447e81a9000e4d8c3278791130516f60a4817f1cda182c7408e6902864dbc3178e790ab60d842aa87ff0ac249cc73e860f00020eaca278e712b0e0ac473b89070d0a23543978e7b28b212a473281231ce50ac69b7862f1cf2484c206860b038639d418683012b0e24a410a8e77240a4c620bfc3610ffe0c342b087fd0ab60c1c2aa87fb061605241ab82230bd20ef42de8e8124e61784307862f0b7e013c039806f00d20e7c73382c90496398c7348e7d1cf20ac41138143180a3004607817f0d9e1e549a645bf84460ef41d58e7f000250822dec22307720ef41d580010b7a602c73845bd8c1218142e285e906ae0c1c18582a52846013c039807500d2399c7348e731cee39ec7318617030639e434282270b7a39f415f81628b7b050c39782b10b8621c40bf44b58002023a111cf57038705242ff84b483071ffc3fd862f131e059638b86f082c71ff43fd8633044501468eb9551253100060288163075647e40b1818300a2070c0008e6f1e4e0efc1de8f231e4a16fc787416383063ccc0a480511d02058c0b286090c0a18dc7638e93250e06fc0e181970aaa157c7428f031e123c1477f8f2f0f8e16f2797c7ff0ff61bf437f86f11e0d3a160a480511d02058c0b286090c0a01d431b8ec71d264a1c0e181970ffe1fec742901f1e5e3d4a80fc19700a2070c94381491d0218143048e931d8e18dc03a816502c63a1490b4f538b7a046476e45bd8fb616f447e91d91d3e4ed408c848101263aba742cf531e6e3cf479c8e850fb61c1475c85bd23964ed27a9c5550abe1f1e90484b70f8d3cbe37e87050e063c463788f588f8f1f1c9664ec79d264a1c0c180511e1e3c4474bc6370232049476792091e253a4e943818300a205243058e811e4616fc74b4e858aaa157c068945d27a13a063ff87fd06c2407a53bc7ff0ff21b0c105840d1cc200ccac541838002060c73f45bf80a206fc2df4917a89e1c9625598448307060c02881c31ead060e02881bf032e1ffc3fe8615076e1c941af860b26de4a0c31a818327fe219e3ff87f925ca16f437e818724623cecac98f58830f1ffc3fc8f052b263bfa0c1c0510e4a4dbc31a8187030a060c3ff87fd0c160d7c94183b7037e23ec93488671e163c1c47b933928823b32433c3b70c2a23ec93495630986049408f8119018a030c43389171daa51847694917ac56044405e80d11d25219e740921d1d091c9639283b70c2a015402881970fe6219c01692eb122e3d2408f81191dba29dc3e587d51eca13847a9491780a2065c48b829915fb4bac01683b70c2a01543f9811f02323af4757920f1d8e1f5453bd00b25be23f447d91d924d23a7cac595630ade11ac24a83fd0b1e50a248bc6090ffa1fe4b1387870f96120480591cb1d3d219e3928f1b024a047c08c8f131d6a3b3c256886691a71ff43fd8635057a1f22392c3b70c2a015402881bf032e1c949dc88fb24d2558c94584c30ffe1fec08f81191d6a3b3c48b807101a204440989515030a3a6c37d84471e311c960cb805124860edc30a8055037e070c01692eb1d3e562c241925511f649a4ab1928b0e4a01440e1811907fa163c2b787450fe6234c41e91990f161fa2392c3b70c2a0154934928b07fa558c2c784c30ade12042f383590fe61f6c08c88d3107a29dc8cc872f0e4929de7808f2f1dfd1c9606280c307fa21fc41588ab11c222dc20d85a5294e1a5438286c50d0a23bc5878afd14ee116c3924f538ffa1fec7a952558c2a4ee2921c3b70c2a476447e93b89ea718d43df4f2f8b7214ea796c7fd0ff65c52777c3af2769137631984dd0f7d3a9e3ec92589d473c6c3ec8f129d3f17a41de93049d333bfc98a92db1e763c8ca338e9e8b7f013418683010b7d286e2f285e71eb63cf4ac38f2c94233a6447d92690c160d7c30b805326c61ffc2b0855b0aaa05240988ecd257e0404785956324e63bf24f7d2690c163a9c7479461289602647a38f2b26224d740358eda86db3bbc0298f031ea64b6c43780c51d1a227c30e860b28c2512c7a18f2726ba0db476b498f8ffe0c3418387fb0c5e519c12086fa8b7f5184aae821486db3bbc781830d060e090c7a989371d4601ac06293091d1907363fe87fb0f7e1f0426182a71de101461b68f5700020c04183830b039a014433086270cc60b042df8353114349bc68582d51ac116fe0a485ff096a301c026830d06023d04aaf9449042901460a485ff096a073494380510ffe1ff49b785e11e660c1c1858f2107623cbc16085bf114219dc4f782ad1df1228618583070582065c3fd8ef9055a286c508878f1de116fe0cb830d060e1fec7858ef7131e490c33a85bf04863d8410f88a113561b244cf524394f60b744f7498f9dee3c2c18683070ce619dc2df82431ec2087c4c74f2f9e42) (q (ReplayFast.packedGroup 6 0x4e920e6c17f1ead00160bf87ff0ffa05242df80050bc24a3c3928f570c3e0d6400387fb0f8e1e342f281cc8f8f1e2c9ff478d800251640bf838b0f1a1f1c40c81ff18591e36009878c9033000447f4725800205243fe87ff0bc2004c947861f02fe0e2c1ac80070ff61c947ab9191039a20643c688ff9cee07fc3e348198ff6001c1ac861f02fe1c948c88819039b1bfc0e68b130a5e29d240cc001071605fc39280770c8a1f1e3fd917d12ea261438186c930591e361f4808e800b05fc30280051eba1bfc7ab400582fe182439286050bc6187c00380051ea2193447d926911ee4ce476c81311d4900160bf85bf0c121c942f1861f06b2001c0008685000a3c5478d864d0e5e23f447d889724d2050c538897311ee4ce477383e91d9e3a6cb37823122f90016342817f0b7e182439285e30c3e0d6400380050f161fa43fc8dcd161e39642938e331eae3d9c3a593a28e4b3d5c3e68f66800b18242f185bf02fe001c0008f570d0a187c1ac87fb0c9a23ec934890d11ee4ce400288ef0e5e3b74754806b0e4a1e546e886df17b60fa410d8e7b032206ac77a47259b7e558c1f48e7a800b187c32688fd23b200145878a712b1614dc20684628b7f187c3c5817f07160d64003855b0abe3d0c78984ef0bd216fc30286091e8a3d2437f86850e5e1f3432688fd112e1fb458745bf8bd2001c3ff85610ffa156c2aa87f90ff6157c0a485e1039a3d1410581ff0d86570c780840d00661c0c9358b1d15d247643c793dc839b1bfc3428951163a2ba43c78795274505fe3e383e70e4a17fc1c580010ffe1ff42ad83070ff60c2c2af81490b7e07343c584ef0f1a36c40bf88191e921f440db8bdf179225e43cd85e116e218ac16048198f8e0f9c2df81cd0e4a1e342ff8db102fe156c1c5855f0f1613bc00084c70fae06dc5e4417f8abe155425b855b07161e2c2778efb1e0205fc784478d8ab60e2c2af878b09de17fc00087ff0ffa15540a486710cbe1784947802100262064a37878d1df63c042638ac90912121c75994591e111e3618083070f1907362df87c707ce1c942ff80010ffe1ff40a481cd0ce2197c47f85e08f1b0d4c3c648ff86020c1c1a9878d0fbb0494780478d836e25d412e895c839b16fc3e383e70e4a001c3c6838b0ffa156c3fd855f1df63c743139247039a3b9a3c6c7c707ce157c2aa85ff1b6212dc2df87250716001c00087ff061a1ff4180855b060e1fec0a48f690c4e491c2f0867b0e26090c1a987dd0f1a3bd478481cd834607323eecf011dda068c4aa478d890e1f7456b45bf8f8e0f9c39285ff06b200042aa87f90abe07fc38f88ff24e219ecb80860f0c4e301c6d884b71d0a1a142df8e990f1a3c747b28f4b1dee121caed81431c6638d4b9d88909d3317bc2f68f1a8f1b1a142ad838b0abe189c277860f0ff63d3c1ac84c70576391c7258ae5113e1e3446c4e858abe155425b855b071613bc7ad8f171e8a05fc8a945bf8f8e0f9c2af85550bfe36c425b872503fe000438f92710cf6189c603860f2e0216fc1ac86851d0a3c6c7898ee71e3a17b40a182bb0e5e52ea742cf4f0bfe1c7c000867b0c1e3a147b34e93834e4c1a742c7f90ff6121caed889124d255f43648de90d3a38f26d8c0010ffa1fe4a2c970d0efd301e00380011e323d1c7ac8f61005a17bc15d889d23b249d4a0b898f9ebe516476148ff8b7e1c7c0ff87c707ce1c942ff80010ffe1ff42aa81490cbe1784947802100262064a37898f180e23fc6d88e8500fa2592742c7f90d3a01f44be4db18ffe1fec7884c0780021fe43fd8aa7165e2b7c34e8f171e8a12242438a1b9d8251647ad498f80fa25d24c1c4132b8523fe36488fe92cf3c847a792fb1ecd23fe03e89668f8f1c9447f87c70e3e16fc230492397362e543658b368f8f00042ff8641000e1ffc18687fd060e052403e89630bc23c3431582430f8e3be247fc0010bfe19047b148f191e21b3436d8dd091e336dc3658db08f8f087c59b472580025bac73f417f890e1f3c2638e28800f0eac0bf800724261f1a320c62528c916fe2b0855503fe07f4220400782fe001c1d585bf289e301a2dfc17f000e301c39285bf000251640bf800707564dbc97b862711e210ac32087eb0d0123c647f8f228e4b16fc2ff83ab00021c94340867f0c4a190410581fd11e2512439348ff9ce20ed479a48f182fe1f1e0038c068e4b16fc0bf8007000215542af872528124d14491472586020c2c3ba829e8c830c342b083010aaa1ae421f871f042916fe2df817f000e0eac0008301061646ac73a8f272812513c1da872511e116fe003817f07560004180830b0c8239bc1d983af1ce616fc7364641800e0eac000830106160ef41db83bf1e1e3c942dfc917281116f626e921282ff0eac0008090800f0eac0bf80070002602a26ec5610aaa07fc0fe843e82ff088c0bf83ab077e16f411281bd030d089611287d50ab60d840a485550ffe158430592731ed108963e587fd0ff63c4c3ea84dd1e39061e1b0838b00021ffc2b0855b0aaa0524790860b28124dbc909944f1d0249cc141860f0c5e103424085bf030e3cec7a38f6109523d7c397875d12361be495f83a31db5061e9b7860f0c16190432782250dfa1c0c0c3864583fe3d72320c0532426103447e88fb120a1be432086438d0a1bfc35046418716190479c81ff1d31) (ReplayFast.packedGroup 6 0x1a142f2800500021fcc3fd802d2b16103c20880c3094225fc5ed86dd11de25442c5844b08da518a250c001000e3d041d184a1079e19160928f4e894309341868307171a123636286db23f2090c59b43a3800a3cca0bfc0051e6600040e1817f1ea2082c0ff8e8d1e0603141d18e7482ff0d843ff87fd029205fc31785e10c0a3d720c1d1f9030505fe322817e834b49d48e58ea682ff05240bf81a51d0218148fc83d30919069600081a51dca06ac1d18638834b00040d281bb1cd20e8e1e9980a82ff05fc002800700020c3418381491e2e3c6477d86051d023b1477382430faa087c8e38b3700a60f4c736417f800e05240bf8f0d25d2181474092ca82ff3c3447d86f911fa47641b0800700021ffc2b0855b0aaa05240bf8f59041618147478e8124e600cc7798f61257e3b6c1d18f47111e49d44c7417f91fa47642f480070002184438184a1172a0f3c1e986570c0a05fc53b840d005a49aa32bc0011e8a39dc44793d914351286381861111fa47642f48361000e00043ff830d0ac21ff4180855b0aaa1fe40a484a10c6649cca70860902d208547ad95ad1cee4f649828f4509020f3c3c644a191f61be4250836100020c343fe83010ab60c1c2af8149286218dc8eb80751d0253840b591f923da0854a5283cf020e13ca250c30d060e090c00380011df2087c2218b3707a639fa198c69911dd08660338088839b18c437d417f8ffe1fe4bed4005800a3d0202dc03300b500160038001000a13ec10c81cd0c2a05fca2c84a10f960cc4975925906de23ec7329269007e18543e3433182fe001400094591d6a0cc408b8ece866305fc002800128b23ad4a0a81211cd905fe0e686150432001427d817f0716001c8c886571d46194c47d926926ba3b3c40c83312b5e39b240cc4fb0abe155425b8007000223fc5c747c7a6ba4de47574657839a086400292eb0c2a001c32b84871cf61f7c19892591dba23ec934935c8caf073400284fb0abe155425b821902fe000427d87df0fe22efa10cc17f04323d5a250c6091b61123673b81bb1e0908660bf800509f60e2c10c83f5000e00042b08555037a06a40dc87df22fa39b4734863903fe1234a2c81fd2e1a39942208e610912104c6d2448d9cda13ec1c583f50aaa157c25b8e7b090e04746de8e6723ee1fb210cc00502fe086408e83311dad086610c811d0009086610c803f00024de40d48eca866300fc00093788433019c01f8001011100160038001000a12340e683311e263d2c3ed84a1037a06a40dc8e731dda3c0431a81ff0cae08647a28f472c5e3a82250c7db0bce18543f993b911fa23ec8ec86f924d23bbc4658ebd1ce612849f58eec8943018444d817d0c363b5415384c32b490cc60e6848d000a001c25083e9066239fc2f38615277223f447d91d924d21f1a198c4a107d205fc19847c79e421fcc46544a1839a05fc25081a90662255477c44a1839a12343ed8f210b72179c30a8745000a001c00087f30ff21fec185865317322e6c5c988fd11f615acc2990df23b249a459b83330942232c5b280491cfe539c04545bfab8247542d2448d839a23e4002800700021fcc4ae88fd11f6476437c92691e9e1f1c78d8819119639ec2468edd11ea16fc77a48cb8c2a00b498281192ac655f4935846b0b1e0ff42b788ca8f8f0014003800102921824a2c88f70f8e3c7475a896307d2047c7364963a4d21be43ff87fd0ff6258c5cd85e10c6a18b47738f19251a1b6ca3647c78002516430480070ffa1fe44b9877f09024d9474f80370f8d25ce3f18f688c9b15842ad85550abe07fc326495d9e9e185400380010ffa1fe47b3860928b223dc32987cb0efe12047908ec9006e4d9444886f9023e39fc2468ee111ea16fc77c48f7800a00040de81a911ee0004a2c89551cfa399490781151ccd255600085be903306f40d48e7b10323bd247bd4031cd11f1ea018e648f1b2e645c78759169d19367a281fd1305001600286fd0c3e05fc1c5800700023c843e38f430faa17a43c6864d1dda23ec93488f71daa25544ae81bd21ea39ca4aecf430faa1e2c3f78b9692ab000447fd41507e91f1e0e68f21000a23fc2f486fd0c3e001c3ea878d037a193447d926911ee1f1c73f49519736116c5ea48ff800e187c37e92ff11f649a447b85e90f1a23fc99c8ee1128704c475647c7800212343e348ff80023d8c7708ef90e2e12349538f0d1cfe030c756481987d243d23e3c5bf1d951e3603089428c7339dc0ff8e6a891b00fc1f492c8800b00140bf80070ffe1fec7ab8f631e4217a431c8f5d0f8e1e3478687050dee1bc410d8631091a3be23c6c6391eba1fec8de85e9000e00043c681fd1d22104cac5889123b249a447e88f7255e3b8440c88ff256e3be247fc1ab26f239fa40cc7ff0ffa004c01f92831cfe06ac77c478d80661c960fe8e908c7317a400380010ffe1fe43fd820b0c0a07fc3618e911e1a1034019926b11221be40608ead254e1bdc77c821b2ff100160e680050e061bfc3228f0c800b05fc0e68f4f000e000400287c71b9a2f5c1f48330800b05fc3c580050fd112867b38f211dde3b22002c7cb071605fc00285c5039a3d3c3c586c50c72187c00380010ffe1fe43a294591e423b242f480370c9a23f447d91d924d249ac47b840d1dc21b0c0388f5d08263a44250833115fa39fa2dfc03f07d2))) (q (ReplayFast.packedGroup 6 0x13a61b1835f2a7610ec26ec695096b028cb4944a1890e1224b3f448d86be3c84236c5b12339110e1b0835f076a439a208c48f06e10f6e01d964c879f18b4388930286db066ca38433187d61c7c3404225855a087c0bc422381ce2d520e1c2611991060e020918680b717bc02d4165897252fc25d405f8b2e119202ac03926c9001e319890e800b1ac4000c55f0ab61ff43ff8001000e00141af860b26de089402a8f3500be060c240944f28aa137477f81c31e6e06e41118637250618d47918f3b27e23cfc277870302c9088e11184f7024a39c2111ceeb03723c8ca48931b238e3cfc3168f3a8387015400281830902515426e8eff044a3cd49b780070386189c3158f231e7e4f54775418380aa089479a800526de156c183830b0abe060c79b81c30c4e18ac27782c1023a048c76981251d725694738418380aa089479a8001030651640918eb88307015402f82251e6a00149b7860f0002502414180071e7a179c0c18f3b06624ee49c581b904463ce2198c055000e00149b7800128120a0c1128f3500be3cf42f381831e760c04185829f0c7623f447d891d24d21d743978f3f0c6618d47918eeb292204740d4817d1126186c76982a71dfe130cad283f70b79060e31786310c5a3c8ca4881831e7d017e11280551e6a00149b787d70fbe3cfc3138f3680ab0cc402f800100aa5164112836c87471eac277436da59a3f92198c001000a0f7c04841878fbe3d5a02fc2251e9d0156112800500aa513c1ef83dd07460004002805528aa10ac186830108520854126944f08ae10341e383dd07be4554112936f0c160d7c00387ff0ffa156c2af81871cf639cc73786390fb6017c0d48e69250618d473c87ed09de39f490284c71c8d017e73d85e70fb639cc307855b0abe4ee402f88fd0c5a24143218e78830f001402a9455085608940928e8b023202fc76a81311d41017e3f684ef177e2f2427e8bd080ab001402f83c707ba0f7c180800128120c2c14f80ef044a4dbc00381870c5a18d402a81fd06624bd41b68e7b1ce639bc73c8e690bce04740d489371cce4a24731436d837a18d409281191e923c947768e8b1daa179c96e4331844a0e8a02ac00526de061c31a862d00be0f741ef800722fa01541b68e7480ab001402f83df07ba45f49b781870c6a18b41e382250c1e182c003833100aa219c9dc87df1e91015647d86f900aa3ba479595551df9015647d92690df2001400380551e0e3b9499c8a1080ab00149b7860f000e23ec02a86f9044a49b41e78ef3018a27ba1e7d2db1e510cc673d8e6f1cd639e473487db00c2471a0c3c00500be0f1c1ee83df00025024112855b0abe489427783a3030e0cc48be8bc90c8a39f473984c71cdd0cc6126822500020014a04805f07ba48941b983c707be12040c386450ab608942af84ef000a4dbc307800128120a0c3fc86391cf639f47398e6f0bca1cbc1ac84c70eba37bc5758e4d0662246a02fc001044a024402f83a30002024411280071cfe04947a481bd0fb61fc45cb405f800200141809585061a182c4948215012208949b7800703861c7c18583070c4e18ac16087fb07b6017c1e78b6512460b541308b7687b7156c2af84ef1cd239f47378e73055a131c68243cf8c56069c79443a39e86049473a422580020014a04830106163d041ed8916844707fc77f41bb96f20b545b341878faa1f7c7a541838e5e4bcc86d875c82ff0f940484165898e2f1a02fc6250449014601f93ce805b086c02f40058746088c7a0802d000a3ccc2088e7e805b0e8c0168f4102fe17940b283cf03060f3c31d800700020c1c18581bd0376482402882bf1db63bcc5b282af1ea905960168f41030e0594112c1251e8d06ee31b86331de63afc7b041658ffe1fec3178164830f00b47a08001030e185c30981251dda3d2c08c91f71da9061e31d807722fa05fc2f28007030e476447e865125ca1c14797863321ad061e1b080070ffe1ff40a481251e8e18bc2f0860912cd00b67a0817f0bca18ec00380010d0a18440dd844308da00b477d8e6b22fa0d5c24681191d9a1f743fd83cf09be2e6c4af934b1722225c3ca8f0a805b3d040dd846d088618440bf86ff0bca001c73f848d23b2128401684fb079e06f40c3805b0e49061e1128186805b05fc2f28005000e05240de865111f61be40168f1b0c123a047628e931dcd00b6003802d2b16049432644a19e8205fc2218e7f091a001c250874523b2259a250cf4102fe06ec2368611088639fc24691d90d0a179400380010ff213ec1e787db037a061c5cc895f12c25794274448d8c221bfc2f2800711fa06f4328446d888605fc0028f0f1dfa39bc30886ff0bca001c0de92ff11fa476402d81fd1d0d110e00284111e6506ee7a083a30376104601f806907a612d20ddcf41074618440bf86ff0bca001c2088e6d0376194447d86f908863a5c7734443843e110a208c411000e093431d917d26a623ec48688fd23b23d041d1861102fe1bfc34286c500020c3418385550abe13a498e846d1cca1b84a2c84a10dbe12341e784b68943093434a872317791046003824d0c7645f49a988fb121a23f48ec8f41074618440bf86ff0d0a00041868307082211b436f86e1091a0f3c739888f090e3994a2c8e7a88db086c10f94311cd11046003935311f6243447e91d906ae3d04308817f0dfe) (q (ReplayFast.packedGroup 6 0x2b341f4d7bb0dbd078e0f183938b7216bc2da8f412339078e23686e101c20fa40098021015e0e4c31e84a103c518f62db912e87270fa41c984a11e9e16648ce4467adfe55da1c9c013004211b437080af01c2078e54781e30152116c7fc41e390f62b420d5c3610036004c1af845b07e20fbc33a808881c311b4070853108cd0386240805b08da1b7c07081e30a6a468c3e340e180b61b7c14180250036004c1af80210b02038454a96f510ba24fc8c4874501e612f2070c3e900260094010801b00b6160454a878d128a15540d58b0d01c2120423685350f8e149ca408ae3140a401c1c9899a8357120402d846d035614d43e385b3a3461b7a27bc31d091709dca5443938af2122c49e8841292a0e4a245c8dd07274d3c4e741ab80b6078c2a781ab15c60d543f941e386be0d9432b41ab8386038402d81ab1565070e1af836523e218e43af41ab8af21fd41b080250036004c0108a95015e5bd405483fd10a63ff47f984c510fd038602d85870386119c0d581e3161a03841aac36106ca55ba0f1c5931565070e02d846d0a4e14c407041ab80b6119c3f940e18fba2b8a02dc46d0af213dc3bf848b07d211b41aa836306be238447188e711da21d4493885522ea190c42589152de656dc8c4957701ba028c02d87450be61a5444888992eb610f4220894f08ae15545688aab0d2e02942c585b301c21d3439989c72c7625a412d81c3016e1b3411480cb03561c220e1c31b0fea26640f181c3269e2204519832b13f503862f98afb11de038436380b5072611422d9cad11556253c3a283550e8e16cc4778a330d8e18f412e87088eff0fa43bf88e30f1b21548ba95b7082655da3bfc46d0af213de2d585a90b1613dc28f8aba8dbb1b7457b45bd8a3e2c4a27bc58710cd122e2bc84f70efe16a42c3848a89ef0fa4236857906be238c42a91750c865bccadb91892aee2a3c06e80a30e8a1a5427b8a9f11ba26ecb1d82ed12c9122e1b083650b5616a427d85890b1a2a4cab78aa687d3122c246846d063615e4012801b00260d7c01085bd07d21e3427b88e311962acc54a83fd2b62225e054947c8f1b0fa444b85bd09161234236831b0af22b3454788670c1e16a21f4c8970b7a122c246846d0af20d941f4878d231224f442088832de60374ba78acd1197219c2d4478d87d2225c24685790e8a1e343af8acd1556457c471885502465bca3afc5810ebd1e361af90fe87d3206423688970b7a122c18d8579004a004c1af84fb07d214d43c685ab01ea219c47191eb23a2215434a87452b6e525405189c72c7625a403e8fb2912f16f4245848d08da15e4bdd86df10ce16a4449d84911c516f62bc854f0b0e16f42d488e310aa57441b1835f0b0e15e42a785bd0b52238c8ba95770d2a2154adb80a3088211b424584f701522a3a2dec48b091a11b418d857906be0d943c686df2f762b342de875e90cf0d841b285890b1616345578867158913de29a84f690cf14bcab7448b891620623bfd85d153d16ce2bc85b30b5616a4289858b155516ce18d857911c6239c42a9175122a5bcca4488dd01ba2b4455589c7038658ec4cc89690d9a09548d2448b891a16cc18d857906c60d7c790848b233a161c2d488e310aa45d42f395b72aee028c34a844111265224ad88a8e89170d7c24685b308da122c27d83e907ce16ac7d9910111c621548ba95b7231255dc3ed801b06be008444980bf018a115c80c90c916264fd437f9106891712342d985791002172c2ee835f21fe219c44985810efe2b5c55d91090916457c8e996f29127004c1af8021015e2a7c0548fee90cf0d7c87f848d0a3e16ca246c8190b6e123240cc35f21f116ce2d987f3960215e440085cb0bba0d7c36f82a92f7623743c08acd127a12f442080dd2de516ce40085cb0bba16cc58086df05521d443c0802500260d7c07280f3207d16ce1af85b321f11b8622a86e08f1b13ec29785370a6a2b8c3c68acc8fbb163c55947c7960214c456b478d88d65a94073872590ae230c24944e9959a2a5c2c084e88dc315f427446df8552273a36ed54f06c204347cf44fd8a3e142457744f790aa45d4b0496f288db11b453784fd0af20d841b284f70b5616a42c385890b1a29b454184ef0f4e147c53d44f789fa0c6c1af88e310aa45d4b79918901ba1d1425e84f68caf16f425b464da37655da321c85522ea5bcc247918888cf0d7c1b2857b08ce16f631c84b888db13f41af83650b7a297c2be846d14d212dc8f886398e8a0374b3f446d8afa13a424684a11e9e11b22dec4fd0636004c1af8021081a02a4ad880af10ba24fc8c4874508ce29a47f784a11ff9119e1af836508cd13f618d8013004213ec27e8a5f0b7a02bc05495b110aa238cae28a6f0b723fe22f3c35f06ca21548ba96f3231203743a284be8b7b13ec27e8a5f0b7a0c6c2bc8a6d0bce29bc308c5a70c1f581c47145bd8c1e29b42f385bc8c1f163c53145e78a4a14b4534896b14f513f627e85e70b7216f22f3c4e90afa16f6537858b14c513f62bc85bd09fa16e453785a723a2179c471858110aa29a424796f28bcf15e41af83650b4e4744471874510aa5bcc06e848f097e29a227ec4fd0b7b15e41af84e90afa29bcbca85a689fb13f453785b38b66123227ec31b06be16ac8e888e30e8a21548ba96f32b6e55dc06e80a30d2a5d6c27bd6a514d1) (ReplayFast.packedGroup 6 0x1fcc047865712ce2afc189825d0b1649141958a15269e0b8c4ee49a7885a13ec2ec85d313f616cc2b6808f16320c9c37a8ab70b1616944718855115a56cc0f28013004202bc54d80a92b6253d41898695134e29224fdc393085927cec2f85aa912b3aac3c8879315ed127606e80a30251126e1b1835f06ca127424d889492370bbca7e46dd954e2b7c221c0e72df510b607d813f13e6110c2ec85d30dea315c18f8261123610bc21691ac88bb03ec2d9858d0b122b7c22e86dc93e703ec231844293df023c597444381f616cc2ec85d30b960d841af86f518ae1fcc22183f107de19ec0e880fb0b661fcc1a3813f2fba259c07d85b30a3e44ba221c0fb0b66315c3f987fb088629ec4f7808f14fe44bc8ce85130b0629a24f7c0fb0b661fcc2218a7b0b3629b4283912e939f0bbcb52464d84c219324d3c26104291fce4ae85a1004a006c1a4891b0aca6024aff951919ba269cbfe858508c6008400980af004a03d43f98ac91526039cb8d47f38b1214243f9810113f627cc054848c8fe740bc7f080a90fe5269e1a4891b0aca6024aff859f247a5464012801b19ba17043c5813b011e285457980b10d8a162428485a502022384b8f8abe9337047c818498f84ba032a4c1d52b292925fe231912e92f3023c4d34975876e3eb24b9c7e528d525c645888e6909b0c9c48b86b7109a5e624b4c32723b5259e0478b2292cb023c55f496381ca27724b0c3492a31257eaa2898692bb2574137980892bb602418f971292ab19d404549518ad615a4551494f816e529a494c5a51247474caa2491d867a0c7c137835292371fecb854917864e1adc406490d864e527a36fd783296a12522d9c6df121a054413785b32f2e2c1a2d9c8010b65244e012801301e524361708a4091ff0c74a6748f98b0a486a47bc76f11970c9414f48958b0612fa439c8730255223687c84131ff1220613b8867866e0afa41cc6710e5520668e985aa8fe7039c54747dd8ce61fa23e3c08f01ce2b6a3c6c08f15b51dfe19790de8e170eac1b08f3306be006c009808b14011b86a53892710a51236073952c835702c406340fb891a06ac07d448d8dc203ec246836306ca1c2c38f85b10e32158c3afc3010e9b0c3400082108dc3110c37040fb81f61d3407d857f27951226189916683c715fc0e1c5970b7503ee00980fb0042110c0e185970b7615f4057857b004a0d7c0f18aa315b602a47f68ff5091203d47ed41c38ff6070a399c26123991976b54891281f71ccc221865d0bb2174c37881e3157e03ec597473388861dfa32ec5d90ba61bc42e5865d0d86115453a8a6315061b247b181c28cbb070c2ec85d30de21ccc22a8a7514c6197454147338ebe2a2455b8733157d1d7e2ec85d30de21d7c3bfc1e316311d7e32e8b2f154e1cce34e8f5c891b0d7c1b0848d07de1ccc3a6c7f903851cce1af8361091a0fbc22a83f5004255e40478aa301523a440e1448d86c2006c009870b038612347998f4f1eae022c73f807d25d51c2e22193cb0dc315fc0478a7e8d8f16542784657811e2952326c33924f5179e1af85e7075a0ecc88045e786c20d7c87783b9223516ce0478b068a0b15fc2ca85ba888714142214511a1f60ed41df83bb21d513a62cd856289630eb41d98fb088bb1db422e4467807212c222ec35f06ca1c2a221c35f06c21172218c3b91f71070e1b1836503850fa633982670e4503861b08365309d023e070808f07260fa424683611e9e0eb479943e986c20d8c1af83652156070e2db85b10ac50566446943e811f03841b0835f038605641f481c3011e10c40e180e10756006c221931f08ce0ec47e3446783860d84889445f877a5b9a221c1c301c2009400d801306be00842218369152a10f434a84668887070c04780e1063617642e985cb06c21774274844310ba24fcabb94fd0d2a104c57c8ff104da0ec41d782131ede073c7fb444383865bd42744431832e0d7c2d588e310aa45d43c696f32b6e4624abb802f014617cc34a843d0822226441c85f1213e5e240ad89ba87d3070c40c408f81c20eac00d8013011e070c7e381c301c210c41f488e30b560eec22143e981c20d7c42a917507d256dcabb80a30d2a10f4041896488630384041897087d30d7c3c690f88387070c288845f12e20fa400980250042006c54a80e1015e02a40408f7287d3070c22f897107d22b3407085cb002616042f388490dbe0a0c040816d0b66028c21880cd049a093c12b899b1482079418f82108b6716041b1835f08821ae40a8445f8a22070c22f85b31601190632696f28a3709dc19194d48a230384282c3ab0a21117e0e1845f0dbe03841b0802500260d7c14180f31f0641141d8904088bf0fa40e18acd08be1dd407289ce88bf037407289cf06ab056c15041c387d20d7c22f81c311c621548ba96f32b6e4624abb80dd01461d1434a975b0a0a25a4b1d83548a0b0fa422f81c311c62154adb91752aee5bcc1af91890bda00bc20680e10756174c2e583610036004c0cb8081011a3ecc7de8411075e22547e789070cfa190437e93191fa50d56aa289c6838703842bc85ab0b5213ec28d85050b0e16340e18ad715920d5456f445f81c20eac22f4643912e5bd2288c01b0026022a17cc145028e0be21f4c0e107d2144444985aa8c7b098ca0f446d863a5b52129c2532441038602d81e301c2)))) (q (q (ReplayFast.packedGroup 6 0xecc47a8f211e9e21ac9788861053a496c76484ab01f110ce00084331dc507160008ee3038a10ce581819b1df25d8438d84fc838b00047718301061616cc77c81c5086600f4764829b287916ce7a0816f0b663d5c0e8871f0a262e8c7b445b380023b8c2f586170b663d3c3ef865311fa23ec43086f924b6226c76493771dc116ce30b80011dc617ac3fe83010ff21fec18585b31d920a6c92d885f10c21be447e889b27723f9c7708f670f964ffc27092ab0b8a1efa2d9c55b060e00f499892631b29144e183830b0f160b0493344fd80020c341808216893711d429284b68253039c094448d8026085410880992301117619e882886cb0c2417f829a80631a0431380310cf90d8e1b182e705c22e121b1cb4d05d62d72111c0e504450d7e00986052ac103ee3c794de8027004c07d408f8ce21fb202dc78b2a35004e2d08013027d00962cb882080430d0c413401380b6004c00dc59f2479004e00d808f16520d7c0128013004202bc4f7845d2ffa03d456f80e71fbd0d7ead989ee811f0d9404795b306c60d7a047c9b1011e56cc58c4365827a16cc2c6801b13620d945898a9b0ad216a447188551362023cb7d8b1901ce244a1b2c13d0b66163400d836306ca1b2c4d189932bae238c42a835f2ffa5bec073899886cb26c409e805b08c644f21b1c26113750d8612a833529450d7e09e85b30ada27bc4ee897882db096cb23401b827a16cc4d8816d00361f2c1b087f906c60d7c2de8b1d09fa15b4c299535133e4d3c5054363827a16cc3c68ac50a3e15b449498532a6a27044cb934f13ed0d7e09e85b30ada04f42d9878d06c60d7c2d488e111c645cc42a88ad2362147c4fd83650d82161422097630146123456f43658dba2a9c22e97630d2a54e21b0c13d0b6605b43c6801b0f9615b44f7896712ca147c2d2985311c225e48b982612f56038427e416d80b6494200dc13d0b6605b400d89b100b61e2cb0a833b0f960d841b2851f0bce488c2ec89670b3a13bc3fc919d093615942c285130b562384471917310aa24d42ee86dc80370c7c2e980250036004c01091f52f6e4e4a2f3c13d0b6613f4c2e88e122e6172c4c389e30bbb1634a6945cb8a3e281227ec13d0b6626c458e85e713a905b63c587cb136204f42d9805b0ba6006c19c8261083a07944c5961509fa064c0b685bd02622814a1a89d489fb079402d841d04c20ce418f813d0b665f5c4b385dd0ff20c3a0b6c0b1027a16cc18f85d30b960d8400d801306ca064c09c8131286a13e40b684fd0422083c05192972a521b0412d86c293bb0cd47d045dd804a004c2ee8281234256f436092969357405cbfd90e293170ce413091c28a27262c4d189ab1332144ca9a49c784de5b7a4ddc31f27d2016c2e9833903ca0994b27496792ce15b44f7851f2a6a023c50a49b184de478a4c2c27127d1257e0de81b31f29254684581ad03365c4249acb1d162651fc5054913affa2b423c6c58d0f1922562b585a8911b06b484f40bf9ff23f1c05f9022909b0ff4385c3350db602dca49460f926a20122ecc8951d562ca43cd8aee885b15c423580e912710e4e000820e80b7016c07dc5b3072603ea02dc6c500b615b4ac686c50e16016c216856d144a163491a85a905de183a216c5d9085a0c7cb6a47119d3a0a6a22ec0a9154d016e22e842d12ba1c2c553856900b61b142d488e111c6249c456871121aa2b141fe844f109a1cac34a80c12a712136362842d12ba1c2c5538ac507fa11742b485a911c2249c227805b0e2243541af870d22722234be880212af11c46216895d0e162a9c02d80250036004c1af80210e2244e4446826304da07f44c293930112430a22ec42d12ba1e3202dc42d12ba117402d878d8b162b1202dc42d12ba1c2c22e8aa700b615b42d488e310aa5a7452d445d8b1a1fdc02d870b0ada1b14ac692350b52289419988e111c627a48b98927102e28ac1fe844f089220ac05884cd2e2e28ea02dc05b085a1c5cb7040e1863a4fa202dc42d12ba016c070884d13dd0386362870b01c210b438b870f0ada48d42c685a911c6215419a80130042257c05791cc81c3016c385842d12ba1b1422e8a9f149e0384594445d80b610b44ae878d109a11723c6ca5b1362179e2c695d488bb10b4385895d0d8a2544ac682e113c503862b4958c80b71c2c22e8951085a1c4c4ae86c5122613ec2f385150a120094009835f06ca016c07989ef246a1e3457984b90666153c0708a1492271174502808f13b91176385842d0e1e15b4489957512ba0d7c22e89e31376271c2c680e70a2a1234820841320b1281640c954488bb10b42b6891312ba2814aa280e510ba23b482a85a90a2a161c22e4a0589f61f1c4fdcac513c6162c49449638a2a12322ecc42d12ba17642e986fa8f8f1634494470bab6610b44ae86c506c60d7c4f7858d0e1615b491a85a905de238c42a812d0256028c21d85810f8d1c2e216895d0d8a17642e984570df627bc2c6856d011e48d42d48a7f05de0ccc4718a1510aa1c2c9a789630255269e40e885b305d25f64be87db0fa2453a4bed1590faa45323f9c58b0b491b0e047897c8caf0cb41a6442d885a0e4c62b85d90ba61bd432b8021002602bc09f81e5068e17642e5831f04c20854bee86c28caf269cad985d90ba61bd462b8347085a349427d8657072616ca32bc7fb0ada) (q (ReplayFast.packedGroup 6 0xc2c2af81630fce3d9ca1f885f0df23a4c77c814b0c5649840c9416380260894035810f005a00043ff87fd06020c2c2d9829d193a31dc4eb82ad055e3be4770862b21a2178479985fd1401043e3e5810f058e3da43e887d71ece16cc7a7410f8f9600043fe83010ff21fec1858f57030e1f6c9ff8f4f1ece1f04b9b85c502f101ae03584df002601ac0a580010ffe0c343fe8301021e3d5c31585e102c617e40e38210821f00b473f810f02a9017602e8156821f000477185eb005a39fc1db806b036200ac15e93ff255e049408f88fd1e9e3b24430943f02ae3d9c14184ad012501ae15380011dc600b473f81b100560c1c3fd830b1df20b0415f934b1e664be44358861287e04947b38f4f00ba13840ab933d0bd63d5a02ac0011dc600b473f81b100560c1c3fd830b00aa0a9c03581ad1df20afc08780731e664be44358861287e04947b38f4f267a0174bb48f56835b156c183806d2cc5058e0008ee3005a39fc0d88301061617ec2fe98291ece28041438b4e80d70c1c18582c100e20b0a02ac02d1cfe0154038815480ab004c02780190ffe15842ad85551df201547b4806b1e6601cc0b18f2d24e63b847a7812f0fe2181c1558f57277a3c82035c0551ed23be40008ee3005a39fc0d887ff0ff6188c0d6886f28da50b410d8ee100d63ab4113937d1ec506b677c862300aa3da40008ee3005a39fc0d8802b0ffa1fec90881251e9e06b47b3943f10be1be4a36942d1dc201ac2708ead0f92089c3168f62835b1fe43fd87e32e6e4bc416384811e423a7c7ab40559df2013c0008ee3005a39fc0d8802b0ffe1fec948886b10de218444f943f1ece06b403580731d5a3ccc02a89370a263d8c7a081d90e26559a0d6c02d1cfe055608c8ee080ab39fc15d8a0125e23d3a016c0011dc60c342ad83070616157c0e28f0d035a00b4031806700d2019475682411df23ccc77082bf043a0aac2198f6909f21344602402d80023b8c0e28f0d035a0c0418385550616157c0168055044a05542de87e50fce0b0414e95a903924d0c76484bf044516f60168055044a05540008ee3038a3c340d683010aaa1fe4185855f0b663d9c14e85bd2b5207249a18b5f16ba12fc93c45bd8ffa0c1c3fd830b05820afc3138eb68b6700043fe83010ff20c2c2d9422580023b8c3fe87f905060a1c7b387e72eed055602a802d00023b8c0e28f0d035a0c0418383530ffa1fe41858155044a16ce2fd87112eed08961638f6900020c041858f67053a08940e48ef90fa20ab463b42c78ffa1fec4b6422596962d3416b8b5c82ab015401680011dc6071478681ad06021554185855f0fce3d9c14e8155268624bc7648f21097e4cd20aac0130fca3da43ff830b0abe072493095571df10156016815500ba01520bcd2ab095a0a6a02ec0011dc61fe41418287050a3d9c76487e320c501567ab802d02aa0b1c799861500023b8c2f581c51e1a06b43fc817900ba4b447908039075e055c4328861242223f402a926b0ca247ec240840d0dfa4b647ae405d9eae00b40aa82c71e6618540e28f0d1ece1f6c02e41799eae00b40aa82c71e6618540e28f0d0f9601720aacf57005a07149ff81550fd205e411244fd8c6e43420bcd2d11e4200047718f0d035a0c343fe83010ff216cc76484ad09fa0a0c0bc878689fb000427e8ee28b6700047718f0d035a0a1427ed21509bf47e479942259ed2000477181c51e1a06b4180830706163be40ea82c1055a4d0c764829b050a2d2a0aacf5727fe3da40008ee3038a3c340d683070616055477c81d505820ac20aacf571ed2184c9ff81c51e1a47e4799805d9e82000477185eb035a017443088fd0c9e402c3828f212ab63d7202ec0011dc6496c9988ec8805b00b477c91f90026052c00081c506021ffc18687fd0ab61fec2af815500ba13bc31a91f7248e17840e487f102f31804108405d9e9e3ccc02e815500023b8c0e28f0d035a234c7b487d7098e3704bf48b9082ab3d3c08e8ee080bb004c0a587ff0ffa0ecc1d68f571e4218ac2fe85e0805b3d3c0008ee3038a3c340d6802d1dc2017479993d702aa21ac43084de80bb004c770805d05560c1c185816f057e1ffc3fe81791e5a18cc1128135025e27ac2f0422582de3d3c0008ee31e1a06b43ff8f5703aa1fc49de8959121e3c820bccee102de3d3c0008ee31e1a06b42ad855f1ed213cc265927f03aa4fe2016c16f1e9e000477181c51e1a06b4180830706a60c2c016886d11b605e49a58f6905821f5c31082ad044a07543f78b70844b004c0008ee3035a1ffc3fe927f0c52130c3ce872f1ece17ec2f08a0d13ca2564339825d140d05e60e28f0d1e9e00b4437889f10d621840008ee3035a3ccc11281791ec6137c99c894289bf000477183b3075a3d047ab8f212892556c74885f11eb910ce00087fd0ff62ccc5fe96d9026a25b2112c16f1e9e156c183830b0abe0b0427795a502463b220bcc16f280100b60008ee3035a00b479986232762250a016c0011dc606b49a58f690c420ab41128179005a3d8a0e2c1c5012207447ab843309be3d3c1dc93411e41137e219809103a23d5ca028ef9038a0004771830706164cc4764925b10be1be444d8ee124c6003c0208f21075e3ccc16384df05820442219c09103a23d5ca028ef9086607140008ee306020c2c00b800b00d201947998ee1075e) (ReplayFast.packedGroup 6 0x2872512ca370baa004400c801f2b96116c0578a21144e47b450e808b015201fc7b64a1b8032007c37580bc93a3008c00c801f135e272450d8111135a040451289df26e249449fa80bd0dd6274412e9066944b05243cd8a149437052c0a78149068257fc4ef9511142b16447c894df049a26ce6a389448d4b03a40a5814f01ce1a944d983412bfe0ab417089c913be5aec2c8885322e6276ea8894de936703a407386a51366276c3ac8a11940226b24edc0e901ce1a9417089da936759fc4ed82cb14251a9624089af14a215542b9875910ae230ca8e8a37074f0ab450089e4855b052c0a78341021a1ebc16442ab8af614cc2dd40e9855616e429b80110032022c15685d50a5a0e9c29985cd070e008c07c80e91366039c35240e98a6e14b429985cd00220e1c00c85d5074e022c2dc80e90d4a29ac23584fb0dbe1d14a6246a59efe410c1d8903c855b0aac2998023002203e429b8019138a2994045807f05be03947b580a92b662a2a155c2ad05be56cc09e82ab01521a92155c2ad0046004407982ab027a28040a782e101ca27945178fdd2d96140c51b4a0b88aa16ea4dfc45b0b7526de21484bc85bf56ccbb642cd859a0b7c4f24555af0628ba156c2ad029e5b2c4d681c706422802156c14b029e27244df82ad01fa04044d68341057d0ab64e4857f0b3204f44d785bb0baa004400c858f23da0ab44d9808b0a1a4902156c3130b3215fc3fc85db00220064011801f08b611544e889b7015e102c12e969d01520ff42bb856322ce214c23489df10fe337474142ab8afe55d43b68533097a1fc425d955f0aad071e01189fb00320aac0888a01067646bc50582cf0aaa1fe43fd8a0100460044079814b13be276c09180e7138a14a4b928eed0e8a0ab409e81c71395282e011801101e63b22500c2cf05aa26ba155c023002227ec079814b029a053c50082ab061e0b3c16a833b135d0aae75882ab1d5d280616789fb14020ab415585d50bbe0b5409180e7135e271419d907f235e14a43fd87c91dbd28060a5814d029e0b3c16a8115135e3b2c19d830e93f70044011814f02920a7414d877501e927de4ed82e114a11a961708a2085ff1a944fb88270a9e15648ed82ff0d2527de17d830523b6154c34948238bb2208a4f7c181244527ae7f498011eee03147eb49e984b603324f1c2470ab609024eac9992e79270606595270b5126ee2588faa934708943b1862507dd267e123974d0c69266600a800b015d265e2bd837323ca14c42ae84b88dc31b84ad8499390aa5aea4c3d68b233125e608f8119206525c61fe884b116220fc0638417089601dc1b3838b07e925b62fd91e092cf01fc03e8ef092cb549c06549598a12169a4a1c0f7104924e63db87b1044924d628495c4925f5b94007926292270c54a64834c91eb0c3c39d880e86bf079412091ad06be083a478c6952ec5236e42a91752f21234e06e987c913f12ecab284b6913725c420a486f8afe16542dd95750eda45ec24d94ab00965622436c85522ea5bcc8ca880290530c9440748118b2e15fc41280f7104d1b7e2b980ed0dbd07de0fb8209061d1f5e407854f104a46bc2d944fd8b9e09dc2e885c509f91f461939569045a476c356822481ef18b48ed868701ed1e363d495cc8ee301bc90147638d0e18bc112408f8a6e023a3a6c5670b4d1c6e18587f90602000414d87868e2716549c847118f8a4f1c3df46e5808e06d41c4860710251b76344809b0815004e00998508d87004cb1c46b18026596a353c0130ec5194600997428c9f004cb09464580261dc231ac013268d188600996588c1f004cb2b45eb80264f822f3c013271d178600996b08bb3004cb0745d38026538a2dec0132b8d16ce009930c8ab7004cab045138026538227ec0132bd5137e00986e4895b004caf94433802657821cac01307290c1e0099540858f004c35342bd802654da15dc01329710ac60099292855f004c92442338026204207bc01301ed089600985e0804f004c013405786b2015a111d2010b9e102a0ecc069271906fe0df86b0838f15ac2c690df0b4e0bbcc0e41c585ba2cca0d6c56b0b1a183a0c9c5711271061e020838282f318ac0e48c5882c7019498f41558c6208f437d406b80020c34180820f26261d3202ec05d00d6313c3648c5480d71b6c3668e4a80bb385461d86cb1c1d01564788c27184900b60209262805700b473f806b021e058c7ab805500563ccc9a581548057000477185eb036200ac1db92af024a23f47a7886100b901560008ee302c63d5c2f5806b021e01540168e7f03623da4309817923f23ccc1db92af0232047c47d8ee11d9249a4068937b2ac505e60b18f6902f21fa47ab80011dc600b473f81b11df20764749851310d60ef44308f2124b64e84764417982c63d5c035810f005a39fc0008ee302f2064c79981ad0296061c74091d723ce3d3c30081dd0466099c1df8f5d1ec61bfc6e641ad821e00047718e7f03623be40ec82b0832717ac0d8802b076e4abc68582cf2849061e0a5817902c63d5c035810f005a39fc31b8e8121a2181c7708f21055e0ef4685417982c63d5c035810f00023b8c0168e7f03620c041858f67053a0a1c64e8c7716ba0edc1df82af03b23ccc7a784fd1dc1058e0168e7f0c8a01ac0b18f690fca0b1a0b1c01300d601540008ee3005a39fc0d8802b0ffe))) (q (ReplayFast.packedGroup 6 0x5242ed91af0112071c08790c312ed176e4c489dd140d0ce619c82d3027a295419180e90bbd17561d382d314a22694509826b13b605c44bd4339827e0d4419c43a78b9a0d4452a83a68b9b173409f43a78bb6175404686f3069e0d441d389db026246bc5608f63044e26522efc78114a20b7e16f8a4a8b9b27ec169813d0f02294452589fd05bf468c4d7408d811a09b4137814b158a26344ad85cd13ca05c450d82df201917361378ac5011a0d240a785d50b9a1fec2ef86c3135e0b4c528813f0f1a468c525455585a626b2046c26f05a6023452b89a91656584444588830f022afc584408d84de2b144c6826f05a62944046831b0af205340a48a212eda56c4054885510ba5a4c471893f0d2a60dc10b8a3d064603a44d788dd1495023613782d314a20c6c2bc826d12b61754008801902921ae4564894510aa45d4adb96f32312028c06e874514ee26bc2aa88dd13ee1604b348a4b11b6023450e9201144e28dc040838d1f1d2b26a4c8a26958b0b4c3c0826f027d26fe2bd89be95833ab48d74abf95822aee2b5915e956f0c8c9e34ab388ea14942794aaf868a2802555c15f2e0d2a9e39486870e55192e325808107892a8e0b386b0953f02ec05c80270ca25fda15cc1db007e0752159c2b905660c3a06dc27d01b501d603a8a48953704bcbc24a978aea0ff42a64a958fd604d43f84a938b32572a547c4752a952a2e13191ac951317ec2fc880a937f14c44df4a83801e002c0884a7f96c22f545e689c99392551253dc33f061209fc4f1495794aa4aa238dc7fd0e3507de00081f6837f00040df41298ae604a207dc58d01f5104601b841089630ed425842cd859a255a532c00116052926000940c948b15ec5324a3b807a4de2389c5250e2528ce19b9222893715ec24d46dd80861e22198c1d1066117ae18285ea884b109436e4a2f8d5e50e250ac3d3270505ce0a181728b7b57742de49f7862e463a4e5c3352d9126762fc8e5692ab0c9cb1a45eb861a17aa4a9c59b127220924a1c321067a219e4a1923c855b0cf4a8c4023865a150c2a3844f28f222ec17895fc803f008c00f82d30559087e126821f205608748624339829a053c3fd833d061d0ab615689a513ee095458b42ad849a05340a4831f041e028cc1a86952d25007e0118011029a052400f824d067260d4109916d064e028c15689cb131a29442bc95b72f762174517893f231223743a28a4b015e219c1278581148a29244ad433980460ce44ce824d0292052c008801904a2095c4a9895503a526761288867133928063fc9786931702a4b4943398d2a0ce405182d32d26294219cc695029a0524126820f064e0c8c5288a3b135d008e5008011029a008c0a4801f049a285419c8a511a8e238c4c5885d127e55dc8c486950e8a084c8b680af135e03ccbdd91a3145e292c2c080e92e4a28f449a8a36931715e40a681492b6e5254051919f135d0ce60a5898b067227dc3fd97c6941b01fc7e34a01942a0d2c4d6c781027d26564ce89950d9226a219cc3391465219e12e825513190b7e05b8a2685a70b7c4ef813e859b0b344d782d313591efe2bf85ba85bf1efc09e8a0d05be28044338fea941b02a4ad98a2090cf15fc4b48327141a1efc09e94c105be28043fc91af065256cc34a8a2104be263452a8866941b1efc506813d1496530452282df0baa173433d895b0c9256cc51080a91ffd29d619295fa94bf11fca394a25ad3e5a723dfca0d0ff20c9c0a6814f061e0d043df4a158022007c1268a01145602ba433c57701525a9c4338a44941b242c0744a01829a05241268327041d277e3fc8a24855b0ab44d749db82960c7c1a78ef9235d275e0a7814906460a6a4e5c2e10559272642a88e312690ab63c0814b029e272c4eb8a01141a23848b982ad139216241a089db2dd2277a4edc14b029e276a506ca01126a0ab44e44a01869628024ebc2eb13ad1efe1758a0c8f0328544fd87bf0b9a004401185df0f0227f450ac9fb142929060869802938b1d1452f47818f0203cc8bd89c491a715e4189834d11a6463238ec2170e3a083a4fec32313f91efe3df8a7514aa0b84175832313ad271652089c52cfd29de0a78149267d29d63df83490bbe03a43fd85cd0baa053c3614a1585d62c7a3dfc7bf13f703a419189fa91a71d1444388d3054127f60a7814913a30a7431c829a8f7f17542ef87bf13fa052c4e882c493fb29d44fe8a0d85aa28324fec14905ae284c4fe878f142929d650b82d7164929c62cb95ca94df165ca894a6d8ad65ae2535c51f2a6929a67e6907f02264152532c5950a4a16ea531c56b0b4d297e06e917a9493052c0088019029219cc0eb808b149214d41b998728e9b14543a64a5b88b21caa52ac7fb069246ba4e2c0e701ca2712500ca01135a0b844f24a4f829605247e19092843f1b144d58221043e4032524c4572c39290652089c50e9e275a520c7510eb22b4a51dc5792ee655da4aac9551a2d28ce0a6814f063e0c3a515c6c1064e60d2512c33b064246ba508c5372d3527de18f8011029a052400f826f2b1e60d24e8c14b0032008c0a7972b0221219ea4e8a5681d304f407446a588b6590a1d3c14b029e219a074c0e9074e0ab450843a785c20e9c074c0e913ee2744011801101e61a9407282e1145e14cc2bd8599146e16ec5128a4510f64154510850d08aa) (q (ReplayFast.packedGroup 6 0x268e3ba8a9487830d5c1ac83c0915f222c56748a7914e22ba422c7f706ba0d6c2c888452905264656e851711151d4e12e96a68acb0d1c2e6441591162b6217ac2f508b6159420a8455112e2a622b2c2f508aa10542b28897150d15963a9857f082a0bd422d845512aa15923a9c4150922097417a845b08aa0d741ad89af15422a943fa83150ff615e43a989610f1a2a444f8858f065657f42a6475393220b8c4dc89a32c220b5c3a949a38af21fd41ae835b110a221c43f885522ea163cb799189152203743a2917b134526be44b841489230cbc24b42f58b3212443df82f48acb0c4c44b8aa515325f3454342f58b32124417a85bb0afa15ec550856515b1264644b8a9c89230bd420a84fb0a6e14ac29889ad13220cbc248888b158d26b64458ad48dbf1d5436f4991882a222c56c89df15b9222e1ab835d0e4b15cc07387252d7512461ae83590b221e3cb9a94b085eb0bd4298853709f610544c689fc85eb105424889ad13220cbc445867115260bd454680e713435cb4b3f42f581525a9cb49824d05e9222e20a888b062a2b3c12e91671551222ebdd89a113a6222c16a8ae7117228224d0c25d305e264e4c98886932312444d68991082a268444b8aa4934310544b089a11116225c54649a1912e2a424c8c57d0386105456e97bb13c226342818af505aa286445cc2772d95125ea5988b913f5124624b8a4509211d4e4f8934f1321125e20a8579092216544d7835706ba0bac5938ad501ce5aec42b88551186221c24b875913b20d24b0882d51342283c3dd875304ee5c5c086823d059112462cc849115da4d7c4b58ac6892310544d693c9112e1242445c503131912465468491153912d61b9888b0e8a5954c398695096a493a144c57905111246280849085130cbc18a87f506ba0d6c2c8887f1056214c4428933128a5bccadb982f2c22200cbf994b10146093414489a10d2a507c4ec49af882a282c2c88a130af226bc4fe4a13941610542c887f506ba0d6c2bc82eb10fe214cb4e96f32b6e2a7406e80a32f25282e20a8a0b05d62bb2505c415148a15e44fe89af12d6164c55c49fd85d62b524d6c57b2795231e298935e882b10544d68597027a0d2446381e314a627f49af8a30940f1d1440286952ca927f64c685190a062934a8c8a38931b15e41ab835d01ce1c94ae848c7935a04f41ab835d09f614dc2988a4d146215cc0738493118e217416e95d12d4a279c5298311131927dea5a96a493cb2154b7a49ad827a27945298a591452164c3fa835706ba0d6c2bc887f115626b44fb8a22935b15e41ae835b0fea21fc429840d063615e4adb812b0146037407389ac93f7164c1ac835b0d9211224fbc0a9082d279609e94c12b66279220ac45508b6105409e89e586b20d6c52c8a231452291c3fb85930d92112445b857711b5105622d8455027a277c1ab835b14a6288c52385750d3a105485b88b293bf15fc4aa489786ae0d6cb4e8577112d276e364949293af511420b49af8fea0d741ad887f10a657422b2c0e70aca0d5c1ad80a928fa5bea4d6ca31132e288a4d4c8ff1431023612e808c934b15f450549a3862a5fcc4d1874f151a1a7456749a3962253f454e49958d3a55da248c35706ba1d3c2b884912b7126361a185cc93131674a554981ae2e4e5a4bdc4dd027507d60fa829a92ef02ec09d495b85d62f724a9cfcf034e43024a1c1e505fa09f41088a8b008a009a479c8f306c5232e13b88ca92731f442a3870a921f1dac8e9978a920315d4c1b48db86b60d744154895863647aa445c5812cfe462406e893d2d662402441c2cf05aa322a433c57f1025208e7188cd91c5e1d6472a481980865f0c07a481184be3e1a0a4c03902911f4619a86db24691e06ae8851510311dae2b498368bef0cf419085850bed1d8e0f2824a8de7222c441858d11291a9e8b9976a811b1a740464651a36652ca327c0e501ce3252322c62709fe04bc198428b85165afc0ab463583964fea008c011153d17de00888668bcf00444a145e18022254a2efc0111045176e00887628bb3004449c45d58022268a07bc01101ed174e00887d08b9b004440844fd802213f2246c0110919001e00880068027004400945bd80221daa2d9c0110d4d155600886508a27004432744df8022191226ec0110c6912b600885e6886700442f043a7802217621cac0110ba50d4600885bc867300442d943078022144a16fc01109bd0b4e00884ac859b004421942c780220e5215ec011060d0aee00882c6855f004415e423380220aea112c011121d06be00882ae829f0044119414d80220892013c011004d0526ad385f7283103a60d78fa2803f068c7ca4011803e03a40088a4e81d303a400891e281d304fc0088149029a03a4193820f14565db2074c14f0f0204f407441c7866a460a074c2d301d20b4c5288011029a05248d084dd22d903a652880e905bd053e0a7855512b5053e0a48011063e0534108869513be25ec25a8011029a0524997414b8af2244a087c19b218102362ba89128033165429695ca80230234131808d04c260240a88011011a097c169810f038d0046087808d04be052c0088019029e0524861937926564a944eb82cc838f1e044ad410f84c2023604685cd210617341358351069e0d2c0468339074e276c2ea856b021e26a44c08171142d043e0a580110032) (ReplayFast.packedGroup 6 0x167c1e04897869627141658b2d114a147c2848896914b0b2c45282cb0ada169c471885506ba0d6c9f382f32d4a2b6447388a906ae0d64ad8976f1542231453e4897912e2c8207bc0f70bb613ba2f0c59b05f6209caa485e093b3166c23a85830ff2202c8ed877705f61784aa3882691370b2c34a889a9323181c1c0498f938a0b2c4c7899093a7160c1ab97a51e3e12a47a649cd8eea5d1a4e2c2cb0b1a15b41ae835b2a7e58b24b7c2cb0b12163457a48bd8b0606bc40548af8eea23fa27cc0e70acd114e8f683a900de4dc2171c7ab0f420532165c28905962c2c22982e31595134e0f5855488a70a242298a3f05c2273416a82eb14060ba457f827712de1dd4a5644538512114c56584d30af22c14bfe8aff05522712269c28906b60d741658b0b0fee134c43f88530512274a269c289059622bc585445385120b2c58582e38fee0d741ad857305522734bc18853115e21fa165c28905962b2c27c8ae10a060a24154828905962b2c27c8ae1139a5e0c558845310a50b2e14482e3160a134c57f97fd147e160c90d89cd2bfe0b2c50147a78b06203c40582fd0d761aac1d385df252a144a269c28905c62c142c182eb2f0228fa229c58f06ba0d641ad89271192135407e937109a602c43c5961708a513e6a3582890f76280c3d38aff05c62c1427c88bd0bb20b44b8189cc917b0a24371815089f30a242cd923d147e1e9c57f87bb05ae280a17fc6e305fd0bd6b0a84750b3e13e49b842e385120bd451f82a9139a2ac41a4859f104a209c3c586c5117a0b8c57087a715fd275e19697bc85eb0a2417a8aff055a2b84928946b0d8a1e2c55888bd8af21fd41ae835906b6163c45e89d7107e03f4b3a845293af15e43fa835d06b20d6c5e742f58512275c3a882f493af59e4144857913a7525417a49c585ce27324d7c59d057a04ea4d6c30d03d2079ca39489b86ae0d6c2b4889b2bad264628a851f15a9263e28a850915ba0ab456348cd957214241568aac918b0dcc285456786ae0d742b38492915f164c55848a78bb2166c23a8349057a585409d84f9b00613e42939466914b162c55e48a3950e2aa4ba38a60912f2bc41568a529117162c5614845951a2b1c518859b0bed1ede9b585aa8bcf0a2409f450b86ae0d741ad8f1f27cd125e3a291a68783160c2f342f5939a0aa4144c13d118a0f04144813d14b2165c24b8a3905ea287c1a488af1451038613080e0878304f42858289149a28c424b82891472164417a8a1f0fee0d741ad87b714a615e441588a50a1a0f023dbc599092e0a2451c82f5143e556417d88a31451142e14482f506ba0d6442285910f1e04f450f87b70a1615e42698a53107a251ca608a47236228a2422c497051204f451c47b7892e0a2417a8a1f1472142c3fb835d06b20d6c2c8878f26b112961ab835b015215dc20b4497827a125c1448525146213ec14482f5143e0d5c1ae857301ce222a24bc289027a1edc51182f5143e125c5188517114d125e144813d092e29642bd81c3027a0a243db8a23092e296417a84a508c11ede09e8289092e29645388a470afa0bd450f859506ae2314518847500fe25841a48a4d0c8e148442287b7112e285492848c585120bd450f835706ba039c28b85731117124c46288a90781125e09e8289092e288c14487f71116164c51448a785120bd450f835706b615dc05483c1114e105a445c5771199125e144813d0b2a125cae58a46892f0a2409e8a29027a0a242c989fb0d92222c24b88b7107e279c17788551292043440b878b2d4a600c51848cd86ae0d741ad80a913ad190e1ab835b0c85227e202814c912f39cca268fae91170ccc24b484586ae0d6488a90e90bfa3de433c470fa2ea2154b7989c523110a2617582888923165455944158ef6469a144c897113e13ec1448a9d0a66222c5464289913e13ec24882f50b320a2429685330e1e263c20a88450692222c56388af1551211617a870f0b32222c5638add0af221144fc83411199263e17a870f0b3248ecb5b82fb095a23364458ac715ba2aa42c888a2851312441448b2124760c9417089d88513233457682f514f216641448ab9164e163c1a488a2919b227c27d85251359227e24888970b32227cae58a9c913f166444b82f52b9629744c78a91113e145c54684752a960b544f8489f912e0bd452e807f119921be437876d113d263e44b85992b960bd452e807f0a1a23361ab8359135d1ede1ab83590f6d1c3e4458a6689231c3c17a825d05aa2334197849114c227d403f8313069a222442588a9131e0f04058850d2e2e2ab2466c8cd15722b0c3c689f4919b166417a88cd14f2283c5938341115e493457648cd8b320bd4466834912c21e344ff88af13d923362cc82f5150228641a088af15ea14b408687af30062642457c58f11451c3e58882f514e622bc299870e915f22bc58d82f514e62ad42c985990e1e0b54504834111462a3c57348a386ba0d641ad850d0782228c49388c908965b3426a48af85ea29cc1ae8359156a51ac4b0878b15ce14342c784d3078222a446647b79f7e44349d490f08e2f0e8490185c500160e12387cacf0a2e22ba252d46b0f6e494437185970ff610342bd84750ac648e4006801d013e129425c822522f512962bd87170e1e103417a80f3094a45b24dcc385093526be7e690ff27524462492c9250eb9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc928946b0dda0ce409a8847134216e486a96bd1f8d211e06e80e52d0e321241fcd8d11b635ac60c8255108e364c19a86cb1aee02dc2c994b31222276c48d89490d2a0fec051884b10ee20fc46e80cb1396259c2284613851224ec39780cd0e1201f4309916b2b3d24ee03f80cc908f363460c825511b635ac4238d8f12d636046bb80b70d9a248c6ad892988aa2122491c07f0c8e5b8a424c5310969211e6c68c1904aa236c6b5857d0af21e34928946b19e61b143168d772b024c0c05b868d1236028c21f84551ab601fc0658847109221d442a8229292a5744b798171190a360406e8b7f0eea58ea48dd1632b6d23762be8579087e11546ad807f0196211c424887510aa45d411494952de646240b88c8501ba1d14b1d8b7e91b715e4b7a80a90d3a216445894f51aed233634e857529ea22ac45891731276246ca5948c587de18ccb11489b8b723f32445c5b921fd21161708cce8c870b8466a461f865a3152151c0010545179e36a88170c3e11220b9c173027d11b61708cb484d3363c8d18c8484cb098c65a8baf06460d440ad86a92e0d05ce0b98265123a0542132c17302a205cc722846d04d209941548ccd059e34dcbc7864284cb09a413293e9178a0b6469b446d82e6390c626857905523334a4a885322e626c471f8e0d29a505ceb148172887301f412d8fa882e711b40b9884488070fec05197b082e7100c21c81730bcd194e72391a3199d179e2b5888b0b162aec3c088e111c6249c42a9175119a5514adb96f52aee179c3668cc10146329c34a80b72f620fec2274173880610e44458abb11c621548ba95b72ba25bccb7a91892aee028c06e87450d2a23fc0b98c430a7e30ba0b9c2891576238c8ba91892aee17b434a874510aa5bcc06f80dd2b6e029c05280a32dea5744b1d81730d9a1b4c36c8e4715ca4c643a3916882e70a2405b8abb11ce245447089270b16113c1fd840111361d1c4628255234a194c0b98b6a918b389cbd88dec913738a4bd88dee9117383c708985d10f625ac4718dd91c0621548ba95b72de64624abb85bd814603743a286950a7f5d6cbd8844186e614fcc1f44398806167c3fd923d0dc651ac36286e7111610e45f782e718a110e618d856b087225ac8d18cc1196a162c05b8abb0dc223844718ca7124e215435c8581089e56dc1fd80a30b7a0df422044399c2233442c580b72a8a24a437088532f36604c6f7892706e61ae422b844f07f610e2445c31d08a50b6e5d782db1a451c46b2087108ca72aec05b88e110ea08a2201d2510b3e1704aff924b0ff6247420186528cab0b3c5ab465386765604347831f0c2f5a3c8b097c10501100e48e888b24a21b1419d964b049a57fc3e58bb1118a0a242b5831b22ee1a6c44d858b157602dc47088e311ce21d4493885510962454114844f08a256dcb7980cb0e12050c30b840300c2029c06f807f00fa1954329488babfe34e45d8888a9137348c16c8bae908b11b444d89b10ad6229466a8923108922962c685a911c6215446689dd11492336aa28cce914b55145f7489b863a0cec3db884511c2238c8b9885522ea52a4adb96f3231255dc13b80a301ba1d1434a963b11362294462cb3f05b23012452c5dd179a228e16c8d3e913734e4445c2d9178d21162b58abb0b52163470a446d88da222c4228e4d112e172c669489784c25cfa422c59f0b82492c92887a505961bb42898e13025e162c4228cd30ada24a427d851d303e370c2d983792d360fd425e961f26552116aff8d3d063a0994422488b88da222c4d88e491c9a617447389150a3e314c12a85cb19a6494436289f30e121a543248bcb02b609ac70b488babfe34f45d8884585b22f2a236ce5108da39243e88c531ca21634130856d0b52238c42a95452e7e334a3e8c3350ada3e82236c7d11ca216342b6846d1306334a3e8ce5118a615b43e88e128443033411080c68f6f09bcb2546f3940e200a2f3c5e718a1190e66682e51789179e46e8bee8b0f0c1c4a145678f4a009229cc32302b609dc4e8450babd20a6c35f92c489f314ccae5407180e20442252c62d0ff24c0cac081532b7e09dcba9445384de5c4a1aec6c92b190d6e379982e86b3115425a435784de4fa2165c63308a50a262f389c505960a2444b835709f6263c1ac85090a3a2bd4540847506b62a94ba386392e9d0d6e14484a5112d0d661448897059615b43fa83590b16236c4718aba86b30d5c165851f11990d5e1ac8357059615b41ae835b0512225c3fa93e70b1616245548aad12d60ab455c435986ae0a2444b89c5131a2b721abc289112e0b2c2b6835d06b61fd49f384a509020d5c1ac85ab11c6239c8ba88a923125dbc3a282cb0b1616244518aac894b0b2c2b6864285130b2c2b6835d06b622942b3828913a60f042c393e68513159c45284a50ace2294165856d05120d741ac835b27ce142c7a68f31079215041568538894b0d2c16585890b56238c45688c109f2129442244f989f20b2a2b3c8a5138a0b2c4458add01ce1edc2b3488b938a0b2cbfe8b27118a167423a888b0b0627143fc82cb0ada0d741ad85a727ce575447182f313c2215409597630ef6037444d84bf08422a92462c9c52ffa2c9c165856d06ba0d6c4b785a727ce575447182f313c22154095877b05ba03744d448a5938a0b2c4c797fd114a147c59348a5931e) (q (ReplayFast.packedGroup 6 0xb548b9892710fe22c449f869f0bce537c39a841723121e7424189248c17335421982d51a7d11b61318a6f0c160b84236832f0d330bac727460b84c629bc170846d065e0cac66a84331a7d11b618a96a7069a329cb48888686b305cc0048345000611b40f2860b049a09741ac8ded01520b84b498ccf0d2a59ca305c699065e60bcb5388851bda1a9c6ec446d88da182a30dc25d0c270bac723460b8ff60b841758849269e3342236c78d08da11ce12e81e088db0d14a34879f0b325434289878d03ca0b84236832b08e511b62bc8315069a5a9c4898887194e1a5442a832302d25994c184359849a097412b8241178e06040f0c2d51a7100261ac800302e6184c2cc800905c22fbc0f0893085b7241c46a41e18d7213e462180e72cfe0ba43a295f5167d002600482510b3258444428887111245cc42a884b2d76078427c89290e9202dca4c975d1b89078671694991c05029e16a8b6a8013494437186c528d60b2c128832d0d72116437e857d081a58444428887111221d442a9175109615e4c1882e12d765bcc8c495770146029405380df0bda10fc21e84070c160b6c05b822904565d740a181e10d42240c93480090c36013c05e901c85b71ae42368e031c225ab41be83a705b5182e2cc84f9095a330430588d28c270d64001861302e51d261758e108c270c543098c4f187609748b38c5511ba24c2309c74900ba1bdc2bc8251065a0c54b088913231a221444388890d2a1d148b98855109660c4b5d96f3014603744168613125220e670191671c5920b672594991c1d184e128834b0c2658ec13990e28e9315e4128832d0e925844489918d110e222434a874510aa2454c1896bb2de6028c06e893b125220e4714882d1c4e1b348d2963b177124eeb08888710aa5bcc06e85793062028c444884b04a20cb48c6874512261a541a58613064658ec139984091df0e9ca354749826a4944a3595810d5e1a3c2bc8251065a0d2cb08918d110e22243a28855109660c4b7980a301ba184c191918a8c270944170846d2c1a325a1acc00302e6184c1ac428985121d2241bc289106d0026144800891ab0a2446a48d9851223622e1c2890b85235e14488d691b70a244774833851220ca417c289105d184e2bc831511b624ec6178def1bb20cb4128896b234602dc1a6918d1226378465388890e8a1a5442586132c8e2e8249dc9d712630bac62848db91b630bc6ec8251126237ccc17885b293124c63c6891185aa345246dc5792d3a02a442c885510ba212c4588887127e236c61d94f50d2a237462a82e1305e46245f7824d04ae1d14add8b3e91bb1e3416a8c0491b70944b84982f05aa38543c68d2290ef079c2aa42d785ae3452424c2eb05aa34ea1acc3590005211e1758dee86b3211c12e835910f6094c6ec8887111202dc42a884b0196047cb7948479bda275c627483f8aea1a7491f89130d8a0ca4413400380b6000a41cce1112d6380a416c579292a574466047318a6e5c721abc31f06ad1a66725887b1be511ce69c887b1a290d66627887b185d0c662b887590631016e09e8172800705cc001805a84d30d1409d40cf88b620e2001c3591b26000c2be8459019e09a46bb8473183218861a286b90646079413195dd0c7a59043af80ad05be5a044cf4473a932251442a86b92b6e028c21f83fb0e15033e001845906b2364c2cc8a9309f214dc27d8d811ab65744073807f10a6215c8b98851024e03f46bb9499183241447e3834512ee4cc2001c3591b2635ac6bb82892dea217449f91890e8a02a4b4986990d3e215c42888591162214c49391730af228d43fa859307fa2a5c2f3841708d21cc446b88ef06ce120c4488d8108e615ec25b800301be033c27d977f26c9184e191826d2bf2056c078929a86b31664537946b18320b2c6bb80b706b235ac22c86131b1e25ac6c089bf1ab601fc7e390232c3e24c4b9c4613983202dc3c68cf3125a408c098967c86b302dc2bc96f501520ff442c891b109622c412780c7082e2dfc03b807f06ce356c22d940a826b15f41ac405b9b1a05cc41f8d77068a166446d8d6b146a016c05180ad015656dcb49885310b2217434d869722e6212c48a893f231204d46c986c92efa46c467986130aaa096c09d801116fd04d6adb885910965a4c34a81e511b635acb0081351b1e09a455b82dd19e504d62be946b067204bc09a835988aa188209acd5b2e7201fc49d87051f9d016e6c68173107e35dc46d8d6b0afa04d46c9805b08aa0d646c7896b279614c46c043598a6e0d646c095d12f76214c642917308665df4679405b82e6363441f81351b26236c6b58d5b005601fc02d8d8f04d214849a7882d19e61f0cc12914080b707946bb88db1ad615e402d824d04b62dfc8d08c85292a214c8b9977d236233cc3c5951480b71f2c364857d063615e451a91770d2a1a6c34b805b087e0fec2ae884701ba03940738c851b021dd42999348908f0a242c985790fea5bccb3f885322e6249c43f977d2362179c39896050f39016e6ad85b900b603940738c851346360202dc6c92de659fc42988590e8a45cc48a91b100b61c2209ac8db1ad615f409a84550c42363c4b588491b01188629b81c2826b236c6b58621026a4944a35824d04b61bb419c8b4116fd18860f288db1ad609a4191950f0c421afcb38482d8b7220b48a841359ab6) (ReplayFast.packedGroup 6 0x16e001805b00120b5e137979680b7000c00483210c2609849f480090c26098402d84a5000656cc2d083210f86187c47492370a760b5c41c87972295184e2d084a5000656cc309805b00120cec19087f90d3223a429d82d71ffa48dc36a8735107209dc97644a58006168402d89550b060b5c29d95b30b4225fa02dc4a50012000cbfe85a12b6615b419d8489108a5ecc12682610c261dac02d86431c5a01f4b7e8128908b000c004833b09121294bfe95b32c521cd62d0856d0c261cd43b5ce4b1c4e16344b1473580b6228c321d83713ba238c621885502511296aff8009067a000c19087f911ba167ca35925124960ce4252868f0c2d187e321876b11c2187c8b98def28fe345234cc56d114a190e72785cb19a9187e47088e322e62154bc588f319a9184e6f5856d015237b46f989dd185d03e600b800b01f1122613597dc85af5e6c7128e40801304fc00194c100110a8e1b9853107e1002600495b30005002615182d70c260b5c151825d0012187c6ec84891be5187e34c832f0ea5002615182d7108e000c09f82a305ae187c2b2832500110b5e1518003027e242c4228003027e0a8c12e831305ae235c4858753065e190a16bc13f00060a8c3c6890b05ad197619395588c3f0a8c001813f0afe255430f875285473634001813f1ad61cd44ef8d93068a35dc4918d8f0b261b243fb8577015216642bf87f9064e079418782a323b61a5432e8706854735dc1fe857701520934151893105ce3212498d1a12b7a109434a8563124b11a4a2349238aee02a42bf890b190a5e2c42c88b1123f53d4489c69512d11cd660c87351ad6363409f800313be364c3658d770b2602dc483d72905e21b82481ca4904890ce61168338920302dc37048f399a251fc638476b8ed616ac28f8dee91bb08b446cd25111aa51aa46bcdf322ce376246ac79f0a25234e39e80d908fd212635e86ad029920e6bcd853b21b920ce2c580b70d9a529a416cd93304a33ca3cbc82d04b61e5a416ce4b292e34e2151c2a316fe096c6c6479d95360ce23cbcb6b17921e445e646d58daa2cfc12d8c4e8dab09541278bc685b717b416d46cf8daa1b3c16d4749adea474c48047358e6a306412e8c4e8e6b094412a8d8c8d4f05c411446458fd61fc432280308d431a54b4c46558ac61d0423f4653863615e434e960329f9186e32987510c35194e660874f19a1187e197861e85b70b6c98c461b8eb238a2305c83311b1179eb509624890721548b8447384da5f7a236c1bd2eb10d6634a97b084cb37cc6f787911a29016e59f89dd1799000e0b9800306b2016c2368e4904ca314c09e8d910c420b84669426584a20992236c25d04cb04f46c8405b8006016c6c8817308da11cc7248a6f1ca20cbc1ac8313069a221c42a82650b3213e4b5d8e2a88e7000c02d8d911c260c4c8b38e5104ca000c02d8d9102e61e3416a8d3c88db05cc2cc800318a611b4196847306260d34443888910aa212cb5d8e2b137e370cb068e1288e7000c629846d065a0d640b98e491c2602dc366802306260d34443888910aa212cb5d983102565d746e18e2b014603744cb446d8006016c6c843598006016c6c8835904a2314c17582e105aa393466984331a790d66001805b1b2237c40b996a7065e0cac7288d3d0f1a09961758e4c83c30c8c38840a78152246a038c4550a625952004c2eb05c23342001c1730006002413280a700e207941ac86c503c2093412e825708da1ae431082e116ae2044bdc801088db383c725832f0b260b8440e8ccf128a0c8c24541e185c207843108cb519aa0cbc2c989a686b35f5c1ac81e10547097412b8bc683c30b84151832f1c9633540f0843312d6393a151c57905c20c541a6918d110e1d1442a96bb2de603740f08ccf06464d3c13b82a283c30c5441c892900564d3c65a916719a901c6001800904ca01c412e81e10c420b5e17082d518e101c60b9800904ca01c43628003014e0b5c18a834d110a45cc236862105c232d48c28cd488db000c0b9800904ca029c16b8315069a221c42a80710d8a46fcb5d96af03c2212416b8315069a221c8ba91890e8a222448a88390a66546c3844071800605cc1328071049a09740f084591f2501c60b9800904ca000c05382d700e20d6622c86b904c61c9a16bc32f065634fa038c1730012099400180a703ca212418a834d110e45d442a888522e61f2c0388ae51c9634e4707859329be207436a82e12d764624abb87970d9e0b4e2f6824b8eba247c46b4071910e45d442a83450b320c54adb96bb2de64624abb80dd0e8a028c41c86952eb614cc1bf934908f2137409d8071049505ae3fe9228814f29bc0f280a70c36212455b816b2fae204436280b105c2194c668896b124633044948c9682d7079455b834b11e5029e1a38a6f0b2e1fec2be81e50f1a51a4a86879f0a2604bc35f8473014e0cac1708c7106465b3c0b4860d042e4ccc1be981a814f0d1ca34879f0b2e5434289878d014e0c541a688870f1a04d46a3816b02be05a4b9c96d10caa2daa053c25f05d2029a132c009000605cc1ac8a6f068a11b412b82d305c2099434c8483194e37bc5d096c705ad120e175848285a70d14236825714de1f2c13181e505c209943058483194e2e8419195dd06a2590433986a905a5120e2c9857905c21fd4b4e80a907fa214c42c885d2d26))) (q (ReplayFast.packedGroup 6 0x408c236913d217a2a1c11381c48c47257c7e740a1b0120c7cb6f80a13012166c940833b0b3a32dcbe0831f0b4209bc37b84630492493441286872d1e0a040989297134e5f222cdd7b5301113b6334814c8733188c1cc40a1814211768f19808842f147c28a8de483e707a4b3340a1952e6024137826b01020c7c2d086f708c61fec2cd833d249a209422e8249079e171c346871522c209ac18f813b061e042c27084ed014207f49cc81f307ee42bc89740a181422a8c10b4a97b01209bc18281e904931bdcac082488b0f430c95e810e86db42f4897913f06da43e20c4c1890b0e0c3a518c18b146125ee13081e5063e25ea54ac1231efd161e13f818b0b0d13a63fd84e895232f74ae88bbe837b06f4547c51f0a2a2efa313c39b0c4e13d2546c54f25cd2a2e99593fb05412a1e5d98bdf12722d1253cd4a917c106f653c81bc95030274a8f4a7d97b25bd45d246838b921a0a0deca0516b906e60dc81bd1f4929e616e82e71695291e0de83bf0fbe2e5a518c7bd058911ee23d87c0945f056c1b291a0941b11d44fa89c70115282e700978b19d127f696193a1102527d6020803d0971271e032806929551a4e2c1884910261a4c0d749af81f24cc20cac19509e11f1e2d588e310aa282c3e389ae84eb458413a84ee81b7041c06d415f82be28c24d7ccdf141627745fa49a183ae400c8fa4081b01258a4040497b8e6627f41084081b0120c7c4e380810a5e6024156831f2dbe09ac2d084650122283402a4081b0120c7c04096de801f007400797c1135d24de5f882148347068c85641b383661fc2434c9a1204506ce1f781b307ed18263d5812f0cf906ce0209846821f043c0d481b3211d07ce84f81b3033642ea040c08130120cec2ce826f04d60ab418f85a10dee07cc23a8a470cbe21a4231860925020f641f2813b09de27d49e684bc90d35d1c51785b28c13168453e41f3b01209bc15686f701020eac19d859d04d607cc940813b02164fec304922b07b20fac84f873ba17a066c49b460983e6602419d826b0b3a4a0409d810b27f64e646a0977104de0ab437b808107561f2c2d087ef25a61ebc3d592a309da18242318a2f13460534af485e30dee1cec8538a7910d2145485f81a9228521a67028e371272311239dc61301ca415c81b8869208918269bc84ed243d07cec04826f055a1bdc040833b0b3a0c7c2d086090cd62a04517897b05c61ff4bf887eb073a0f2c906873b061e4bb40f9843c95031684c04826f14fb118c7e38125225d18262ce87ef0fe24b4c3d58a7d134628bc0a682250c120fd41ce84ed254204ea53ec59d08c60fe41fb8607071213b465b813a94f3043c0d486ff2189043e08790a48103602413580910676167413782ad063e020423a8a470062600c53bd44309dd291e23a954b0b3a1fbc3f887ab153616cc3ba87ff03d2291cbe091608103168423280911f8e44bc02a8081309929ce5de878117b1299ea1b84f494c35a642774a5d82b6597c8d04a5993324c7a52bc063285d29563948aa70df5294e59e8b4729b62cc2528d68914a23dec0628fd894a35a2406180c11ee5293e1fb83f1025e0e22526d0471f7e044c8384a4b86f20fd2524c2e30fdd068e85e81a31f8d09d62af8275061d291e17189192d1d11ce3348472947f0efc1dc8fac8a5311d429493d28e470b7c39148939b3621ec6d0474d91261d3251eccf119da0da4675490387de01041fb472384c60794191863d042259cc391899902ce240a32cc7290e4e19641834a398646465a51bc5512bed28d63b986650fe128c60f4814c945705a4b1f4a2984ba289e12882571685288e195875294430cac1968c00943f039c6f44a1d82b65c1a42dc85b2c21195e128865694371b14a534a19ae8e18e4ba84a1788ea14a4aa54a138a52600c479c5290f5623ca507c37f015a10f2505cce72f0638ea504c0e71905281e193855108f6203c3c291da9407079455749ff815235ba4fec045252d27ee1bd83f493f344d437f9138920b073c10948a5a0a2047c7e346a3920a1a8a3d8c8a50156009a140c7b10ff627e4140968f0bb125de4bb907e93f317142e485c70502497a4fac3f107de19dc51d49e18d1a5f2a4e5c9e11106272c67c49f1ab02209a4f6c25d04a2316a4f0c88313c1279e0ad826d22d9278617582e118ed277e16a8d2893a70b546a749d1a54e0b224e5c2e718cd27164e28c8b1b3a1d646c349c5a56232343a78c8293532e1416e8b6291070b7444149a78612579a164c2770591268e35f86af02992296452802692a7079412f820e88db11b44a949a1a1aa03047fc499fad3213c24cbcd7f016e308a4c7c9650b5512563a78494926f408c89e9113126e42f24c6c307042d260e1cd866307dd25fe828811520f5015637b805522790a3e000828e92eb0ac4500445faa42117c4ba90e692f7197c335814c92ef045482a496f868a25ea4b3c47b09e5258e16a82e118f5250e2d59527019924ee897907b02363f1a498c2230ac5248eaa48a2e91e711d42d982e311af0df4c3248a585624da213ec27d057d228e83d81191f8d21161708cba8f0b1af43c248398d6e2a2a3cbc2e1197d1dae126982e8e6b01a49fb46d59ae235a4a6d8c7e8d330b546a9464385aa34aa30fc1e504c6083a309cb61166224e45a9445da97a541422e44a585620c3a074c0e9211d) (q (ReplayFast.packedGroup 6 0x56c3fd83232bf6079c1a182772d1e05a40b383a70aaa58544e893708e9352b415787b90e37061491145a38c5a1c422a5c27702b60a6cb9894ac87270c8c0f283932d9d135613b83411402079c191968f1531134e26995fa894f056c4a9449d90ee129a241d175062a201434a9842883b277465c43ff8aaa573a066c0cd3011089e3b788ca82270d0413b968d06465a3c16694350206042407e807d024e0374a67829b0eea1c6c0b382b12bf50336089856900b6162428485a511c6239c42a884b1362089c1ff889701525becb7a80e7019a1074bfe97b5178510765f08e3d04d61dd424e40cd80fa033412d824f18bd0ffe473884b11c6215419d800f0b42107453f848907fd089e4d8856900b614242c485a511ce212c11384d509060c7c16e923716e9120e18f923717bd089e11389b10ad2016c28485890b4a239c42588e310aa0c7c007848309aa48dcb7d80e701ba27f45e144d580fa0bb472d80a913d1120e2b4805b0a1216242d288e71096238c42a831f0b421074bdb8a7e883b01f4054978b019a096c67142278ad2016c28485890b4a238c42a831f044e0ffcbda841d04ee0bb453c441dadea0b746a943ffadea282a0a4c79b29b1044e02d874913620cec24181e51402163428485690b46239c42588e3115a215447088c922e6168405495b12df6243c09482ef01be038c40e881b0d8a186420e8463016202e405d897b018e1a5403e807f00f2044ca9c841b0832152c1ff814909aa427c9458aa3113a26f4417448380b626c43a4858d0a1215a42d188e122e6520c4718855090602a4ad8812905de52c445789dd18065ff460548af9a625ff46a4448380b626c43a4858d0a1215a42d188e310aa23848b980a92b625bec487812905de0374a588483115e27745f697fd17e9120e13b88f711961dec24148af998a5ff466f483b8ef6232a3a4c05b0b1a14242b485a311c245cca4189b110761d2444b8a9a8e9315a43a48d4b13ba303241dd66d00b626c42848a9d0b1a15a42d188e310aa02a4b7d8749121e04a406e883b115e38d44ee8c48907720ec4ee8ce0953b163428485690b46238c42a88e122e61634ad8874905de52c440e8e590d96318254dc749121e31e2161c21504260c240f3815d0aaa0b0a24ec15b14ba12741504a998ede5a34bb282cd0aaa50d254bd8250f1e33e2548c10120f92a3e8b98a8b983e367ca4c8d7a950f0b5468f4a7385d20b845a84a0785c2281a532c2e11959291e1738c7e9477525463f4a1b91c62154b5d82d51a25281e16a8c6a940b35bc5358cec93fb1dec47f45cb8b96328a4fad495195927be2c1954d13b11ba613386e92e9520e63748838831300040c449c786c60b9495a49ab924e529a4d3d733004d267e2c69533102d226641b8898931f024c82a497da92a2fa24b6cddb14d6344248cc0b71435220670f85cb197920ee5028bf68d231a4420544ef940a2fdc4ca8bf2832b065427748398cb61ca2348c691061d120e2418c469023012c4fe471588ea281a304c26d0e290a563048680851f0a5414747db8646269a3e3c50308591eee193883880b7003c02d47b7879a4ea23bcc06326491cee0f288108d5f1f844b64687867e27ba27ec33f09f910462f984108bab1a1c2ea46138a1220ea2cdc30d2c650d461338350834b0ee40d24587865a0cac5ff454185aa346a293c32d065e30da285c325055e203a257c1e703d2102a252c07f131d120e71989dd1c75117619180a086db0c943bc880c869f1b2c6bc42f586560cb46064281ade21dcc0a6418983ca062213ac10d0f760bd20f9c1f30df502868ba80a0849318a427741ef86761eda0e2ce53151506f6020838883231674bf8418d938e27d404440a1a95e120a040c919094901b690995d30421003ec049629001e117202ac6cd1cb5003e0078055075660242cd80a12b66020418f859d06764a04b8b813b2c42042c9cc8a3b26f24fecba8837700da1e0c0de810f0b0e0cc41b6909e80db4fec2858a8a801f0154c04826f0b360284ad980810b3a0cec007818d196e071409881ef04924c5ca1892a72a024b04036902927c62994a7f82b1032213d42e284fb0a4e4d842b6897d0f8d092623690c3095e0f741f381ff03fa267a0f7c0b103de53fc543851f140a184c9f18881069d07be12686c5245a09243fd88250b8e10148098a8f14e647842d5898f11c6239c42a891515221c2408c87db210d063619d859d04de0c7cb8b813b02161ec40c680ad017e0a04a7f834f08da430c25783e7000207bc0b38274869f15b454382dd16ea2dbc4ee8b32850348b4124828103d21abc51c4055b01209bc1a785a108ca02042cd8681226a0284c0480911f8e291c897859d0a8211d42c08923049253fc03f8054843f087c4d547158d725eba140c8250502209a23dc08706ee0fca113cdff2dea397a0d3c47b09e90286c04831f01425b7a0cdc56d14d502860509809069e09ac0d38091250209bc2d084630b3a5c5c09d962100ca28ec9bc93fb0082427c1d590bd20a243e439d819b28360f5c89741a7b01209bc2d08463034e071609888a2834f071431d80a130120d3c65485a104de118c135824d01021674b8b813b021606348118fc7227a42f411381a716862cec5998b492ebe2d120e2c0a130120d3c2d0826f08c60204135859d24a25c5c09d810b031a) (ReplayFast.packedGroup 6 0x56dcabb82cf0e8a03740518695196258ec16c8baa81f7038404b800f01f60c8419b8df30ada24d44718855118252546588277053a37a450f951d0e8a1354a568dff05da2eaa07dc00f012e03846f98e010ad6170c471885522ea4624b7994950e8a037447f8cb081c3089c07080fb012e003c004819b1a3233b404b856d06ba34420cdc5090b1a0ccc3cd81490a8a437a07dc19b01f60384130822709aa025c2b685c311c2238c8b9885514760b841978cab2966328a07dc0e104c2089c04b800f09060ce4474856d0b862384471917310aa12b43c780fb2362359a256cd6f2d76379219cc56d0b860ce48e98a3a890735b41adc2eb1bed066e0708227012e003c6f68d6b0ada0d746ec40e1801e025c113826101c20d6c0cd97fd0ada120c2e188e111c645cc42a94830bba2ffca4a889718d5120e2b685090b1a34646f181010f3616fa0cdc00f012e089c13080e106b6066c2b680970b8623848b994831a361e3c8d8896c833734640cd8df686b737b468a83330ada29ac6f797fd1bc21454a5b86c91bb1038602d8261044e025c1ad80e10ada170c47088e322e621542ee84d50ada58a44be40e18ada025c1ad85c311c245cc2ee8483012e038461997b505da2ce214ed7630ef607dc14e44838b8623848b988e310aa27d43c791b10b950d6e2b6893511c62154a4a8cab09aa24d447091731bee03848038c3084c315b40078097044e000c2e188e122e6520c471917510aa142413084ad090633b41ad8d18895b35c4b5d949522ba0bac1748de7195e03746fe84ad1751120e8ba8855090617741ad8a3b182609dc9a7832300022272241cd6d05d60b845368df70ec232aa130c00f012e089c00185c311c245cca4188e322ea21541308d1d1a3256dcabb85dd01461a543998bfe84c3025c113800f0006170c471885511c245cc1308df9292a17743a48cae84c3025c2e188e311c245cc24185dd09ee025c42a831f12fa09848dc448390aa525418f848b19550d6e197835b2fe61c04a5b4149a90604040a44339908e14243bf878f14c90b4e1708cb0844f15b4007809706720b4c24185090b86238c42a915d292a0b5406e82271962287c41d8d1e844f238c42a915d01ba0b54a4a96bb05d61dfc3c586d9064a1f74113955914351f7668d87bb9076379236ccca513ea29cc3b687dc89070bac1708def2d6a329a169c6d90b86238c42a96bb292a0b541698cb11a3e0bac4068dfe85a70c4c2e182d511c62154a4a96bb22ea14242c4832f05d61dfc92294b705d21e543cc824d05a61eec41084831a3920868ba832f296e0b4c406c28f06461dd42458de68f7737f468d8ba7100609dcb4242d3936a32bc0d688030d0a0b4a36ccdf31be224441758def05c2329c2c6874d1bc218f63ba828e867315b419c45698db2214a19cc33900b6025c2e188e111c645cc42a863d2d6a15a231ec05b0b86238c8ba88e122e60ce404b863d03de35cc6b89483231233b43b0c745051d18f602d85c311c621544709173012e15a651d94951962520c1ab8c6a8673025c02d83390ad21fe42e188e122e626c46b98d6f140a401c13b96cf182515a619c85c311c2238c8b9885522ea15a46b98d6f1ae2401cadb95771826028c34a863c8ad3170c471917510aa23848b985090ad237fc70096f3231203743a288ff05ba347a2b4d17510aa520c2a794b1200e0bbc095812d01ba028c2b48d1d0e93038461a4569835a462434a874511fe18f45ff454f863a37f42458d1a8673153c2e188e310aa27d419c85c311c245cca5882ef200e238c42a9495025a2fa405187ba8a9f170c47088e322e621548ba89f5292a32c46579007063631fca4a812d195e2fa405195770d2a1cca19cd49519610bfe7028d2702024662116c2ff121a245c11683390a9e15a236cc8c923311b4e928946b0c5a167c19087f9067657fc3b7833911ba4c0c0f4968f30c2516c8b0461199de0e3467545ef82021e6c8cc449d81ce466a147c323068209dca679765053a5a3cb46828f059a1272075c77501d5170e2c489588b4b0c9c13b968f0e9115a63b088210dce0532277c3232bf512b63ba835488a7560437a86311465025e04b9808858f0b7467740cd85ce323204bc05b0a1203342cf85a1063e025ca358221045a492c25682c708c620343f1912e8443167c1e0805b0a12003c2d0853b225e24742314097ac52025a0fac31f0441025e2d0845308c615a402d85090b121694471885511c2249c066859f0692025c5d895ff0b825a84928912f0f4a42f44b99303226a44e40d48a7d0d3a2d1c4198bb4812f07d402d861105e614242c483fd0ad24f9c238846f05e20c7c2d288e310aa5becb7a80dd09de025c63082dd181a088643b93e4812f15a428485890b4a238c45680a924a654e42f788552df6038cb7a83fd11ce212c470892711da20cc4a780b7162a1b4c36c8221012e170c03c883689df15a428485890b4a238c8ba885511c2249c457883309dd18462b4805b0a1216243084881863e21dc9d647d7acbe57ea0fac05b0b1215a428485a511c62154473884b01525becb7a80dd1882220470f8e1b04aa0bb416e80c912862ed469580b100ee09ac0fa89ea88a70c7c22980cc83eb0c7c13b81f5156d1dbe19187fb0ede56fc11686ad0fad22beaa28ce08e9309dc1a18748913b45d442a965290ef)))) (q (q (ReplayFast.packedGroup 6 0x1f417c434f8db60d3a24eca97105910061d487ee86b3141c3ae41ad866a15b486f94b70f2a1e6436881ac85f302dc4b287f285b71b346bf4139816e54a202ec7931aa50156c2c805d01c20b6c49c88f90ada457c47188c1064a0154c2d94e511d2367c3a28d8b093a016a02ac80d0dee15b48af88e3118223844938939016e16143fc858b0b421054007805b234e14ec3a2876900aa113c81283fb2f8204e425940558d9a015424e8e3685b7038416d85a1136204fa16dc6f705b61f2c2b6915f11ce245442588e322ea21544708927127202dc206858b0b42016c284880504aa1b340b6975d2a52114422789f30e12028c1fd84010d2a179495797b111fa1f7435142db8b4215b48af88e322ea21544708927127202dc2c5800f00b6142440282550d9a54a4227914713e6028c1fd83590a75017602e80e0835b16342b685a711c62154b7a81ac80bb15b4c2c805d0a2a0b6c35a985b11f25d8c6bd97d530a61e3c02d42db8a2a1034406805b0ada0cd4a5b86d70da2614c3ca86fd035a07bc6be41ad8b1a15b42d388e322ea52dc3fb831b035a200c17c82da8a2b35fcc2d8e2300b60c7449a88e304de028202ec56d0c260174419851511d22082419c3350b1a15b4a5b85a70d9623848b9805b11f2401c70c482193ba381202ec61300ba2036284805a80bb0cd42b694b70d9635e470d831d001e0172309ce1d101a388c02d91a70e8a1dec70580e70c25203618d87811c16016c2c48509126a47ac8e888e311ce1a543a28855115256dcb7980a301ba5d6cb1d836706e62edc3258db68fbb571447188552ba21f746c5826b08b920166cd8e5d063656dcb798803100a028c06e87450d2a23fcb1d8d4d05b22f6a3eec31b0ada5714471917510061d1442a96f301ba218c6c58bc311fe0b6469a47d586fe0df445347c599761b3466f477799721ddc66247bb99761ddc66347b9999e218c66247b398be520c60447a99be61e4c68f47a7a2961f548a1405580aa38823bfce230d9a39723bbc58b0e991dbe0f3936880bb15b436d805d0b86066c471848b1a4d1bce29a86f28ebb1e3c86f474985d6274a260c7a309811d0e1a4876e8e6733a449c8cbc8b671ea495c87e90dc61b9c2d946ef8d2a5a0a36fc43d244e0df444f46d99f7e1b4e51f83388d773f04c0783b31f69199602583848c735944c23460b81a24a122fac62d029917be54187888bbb002c079435d8b060d722e6c5910bdd172e2c989aa8b7f11d427445a592965df22a7c54f0f4e1aac35d87670a26177a2b3c405035d07b60f691c48a9f58043d388bd0eee1bbc2ef4545887a10fc1bf8407004d0c0e3bb88d684f70c0c184827b13c5150e1fe84da8a1711d44f7414788d6140436f4145828a051c43e44f784aa071a24ac46b092913b629294aa89b7163ca8b4361a96225041b044d5904e209499b862d2b021f1426d9548895b0c942e644a7867e060416697d887d353ac1f444898af612ea241c66508df1acc3954395863621b21a1c3432b9a209c1ca87b30f721b8c276872a88c71e8c13b87650e86533cbb280d48783056c8d08a5d0c720d921d3c3a72b990e4622d97ac845b08b41d0438f8afe142a1b6c6e70acd0d86280979e855f0d842a1949c830b0614157435d864e204cbb19426867b5234a134339a1e6449c1dd8fc0845b1dc41164337b06614444dd422d8c5e47e412242218646129a10bd8090037006c070833d042e1dbc110401bb01216840078173042e006c0708097045a0cdc16c8bb117510cde2d0800f02e6025c070801b042e08b408085890a1215b42e188e11192167c19b85c10f16135c23795c1067a1f2c471917510aa0a0cb799577231203742f687450eba0a84490921108220b6408f8bb1038a2e7c7e68fb30a6a484a19bc0970036085c2d0800f02e608b42b685c311c645d442a96f3231203743a282dd05b20a840ad8ba6845b15b42e188e322ea21542c48d1d2b6e5bccabb91890146037434a87450e6658ec5ff8b6700fa093c4e080b71a21085e00d8097001e085c19b8008842f0ce4070859f042e08b43694339812e006c070800f0b4205cc09f89c918d60b645d88b50866f272414eca0718fd0a2e2fa828a81f70bac1748ba68037038404b800f01f60a74aff8337126a238c42a801b22ba5aec06e82eb0f75006e00d95ff1ade0d0c2d282ed16f10cde004801b8ff60c94afd801b28d61a3c3dc83a7055e0db4302965e853b03ec07095ff0b3e025c00782172bfe15b414e85c311c6215451d82eb13e90a766538def2baa162c6ec421781c2025c00785a10782085c29d809320aa089e07280e7194907d61c783910c15057e13b88770646227207dd8090ada038404b800f0006170c47180fb063a09dcaff88c1054e153ca54831d04ee0d0c44081f52d1e1d1406e919b1bce1df447740fb81c257fc2b6800f012e000c2e188e322ea21541a189f5292a32bcadb957701461a5418f82ed16a209ac16182151a8e1ecc3dc815e81c3025c07080fb1ae62a1c04b822701c2003c6f980fb053a35cc2b689350626238c42a812b292a037450f883b19610a766fd8d730a1216242d08e0114c623b4421825305d230dc5d5825f08c6098612e90d481f7098404b80e101f6347c19d82d909122eaa130c00f012e03846f980fb1a3e38042b585c311c645d442a91892de6) (q (ReplayFast.packedGroup 6 0x115e37684df0f3a1faa229c2cf19f5110613191c2886333b44808cee885f0de4b11441d81ca28221a9c3531b3e1e4c67e42cb859651aa16dc34f05b5104e2c184bb102212da207c6b706b9100e40a849c878b16042a2433d86120cf21acc571092905262c8814886a7130c54b43518ae634ba19dc59129e50cde27d86d2866b1724253431f81561dba07bc0f723b50c76193869285ff1b24328428b8ffa23d201ac03505150b0e83c912d09924442156c6cb09ed0a5e6af8d572efa33aa149c2772b9d06c631181b112be4292135c2970525085e6b9948319d906e60b08d84836f06e486981b71f8107d60c582c883df16b437841c58a6a5d120d6d833066e14442588430834f07944f386a906a1066e897907b0992444a0cac551298d05f63f382a082e725e422041619aea1b246c5415f82c25b5a09cd07109a2443208fc6630cde0532089c4750b0213a420287d481c7069c27840e185d6277a06fc5c90b8a1f22065c99b1f15028615d85ac812f479c0ca405590aa104c207812d05e620aa00dc3252475003e02a801b001e025c5f4400f80aa006c0658bf330120cec0078bf90b1a0284ad98bf70ad616a447188e7063e016c42a88a90a12218c0cd889523a25bccadb8bed17c61a543a280dd014657b4bad8be706ce01fc32583c516621bfc135899f0f160b0a050c05500362fd402a801b01962fccc2e88e122e6003c5fc805b11be1b245f5400f8036032cc04833500aa006c06585a13012167c2fb8bf70ad62fd4c2e88e310aa45d400794872aee462418d812b2b6e16f45f6401bb012032c02a80e301c2006c47c831d00b6162428485ab11c2238c47388e522e621544609175115221442b681130e9a028424596f32b6e55dc8c4826b0f66037405186950e8a057c06f95ed2eb6066c5fe83670c962cca089c50918ca066c6068113051e2d1c3ba854b1891038e10b9809019601542d0801b055a167c2fb81730a1217043d2878b06760c741a9923d29ee24b492587fb0b56238447188c910aa2ec44d181530dea0c242028a39023e038c06f97b1014607f4adb90c3168d038e2c4886323320404606401b8036038400d800f00b6038c18e85ab11c6230409c8c63033615b46058277295231848d384150e8a34bc623413991c6016c18e8139082a5ed40be827729520bb45a3417d82be066c1768b3282bf303c16c8b488273238c460885511c245cc18e856d027209dca54815f0f1e52c417796a5188a46c461c415f9896319424b8d2e8273238c42a88e1119245cc2c48139033652c44e78c028273312c17f8c0e81c7147c2848c508037006c2cf85a10bee003c0b980e30ad6170c471885522ea218c0af95b72de655dc8c480a301ba1a543a2963b0a7e037a071c59f0bee0c7419d8c610ada24d447188c101c60b74606827711025a3c3be84530bbd038e6248d2f05ba1d144408c0c8197257406540df98060b6459e40cb80aa60240f78bf9001e2fbc0cd835717c502962ce901280ab015409c9809035a0cd402d82172b6624d447389151096238c8ba885511c2249c43a80a519c2339465e825505da02dc36680cb04521c240e28b5e814b016c28482170b12003c2d0817d12d65bccadb95772312037407180df0146029434a85ed0e8a1d1c29f8cb30eee270c05b869703ea1b3422841c584d601dc0b7863b03b505f62b585a119761f14adb95770f760714051869502f90cd618f859f29ee492c2e0859f06920a463fd961903d2185a0d6c95d02730154c2c840300b6162400785a1035a0a446738ce30a3e0954070985d0ada2384471892711820cd48d386c10e8a34bc6658139197d0cd6673985d11c62154070851f0b12168467484a523a22254b7985bd2b6d0a4619a87d106b2337a0d6c05b001e168407086b9035a339c647985b0ada24d467488e311ce25ac18d885522ea22a4665812d0256462414880a301ba1d1422b975b197e10bc1b3838d2edd06b619a841d066a1bf4070850930b60d640d68ce4883b322c1acc56d06b1100e02a8403083a56cc070441d883a016a252c56d094a27746748781199512963dc8ce0883b0384399856b0b86238c42a91752de657448c480dd0e8a107449c80b719c6332c12a95ed094a12ca20ec41d197d12fe0739050894b147425244b38ada32844ee8c9a8807616402a89b10805113e2978a4888833e3408a8f82885f324c49c8ca08807320449c8c8e8523160442a91752de656dc8c4957701ba028c3a28695087e157414843cf8ad25a9217fc46b02021e4c26b42f981e24f9203cd5b72aee028c350405580aa60240078079063a247428342918b02110425f41c5838a22d43f941c5816e113a09cc0b702721b34201844e82fb0fecbd84079842e49442cf85c103de560434687a506921fec0a9831d246e592c1e795bf0d8a53dc49682ad00f1047e940963080f316840b985090b12093403c87752f62028c0fe82a101ba61b203cc5a102e6606c1848a3904f203d4284878b0f9601e489790510fc6047c0e28fc680f315b42e188e7122a238417f87070e12179431d8875061228e413c80f50a121684232842f075657a414881c508da12cc17c80b70a2a01e4114810102f912ce5d6878117690bfe46485090b120bfc28a84b302022dba28ac0b72e3d141e1a4925128d6560431681e90e210b1e1638d7a8967) (ReplayFast.packedGroup 6 0x45ea38dc0e70d851c1e4fc913c8deb419c36c811b26623ea236cd06721ba045c81d46d7a63e5042369c80f23b60a2c3c240d78a4a1c4c06b94aa8b1b0b3c2c646d18ce60242366c50105c2161215ac1d5056a5b62074c0e921651b2e0548d688d870c4c35fc8730cad1aeeae8885d127e0c6c4b594fd1add1ade17482ed1b2d1ad635f86b4887f1a3421f46b586ea4aca0ced09f033a60147ce46a78d76603c1df83b5221d0d3e1eb939e85b70b6c1a78d9a85f31a9c4d441678646059c17c46a985d20bb416c8cf8837706ec17482d919d91a9e17582e905aa2dc2350c7eb00621fc228ed30b00e654ba285cc3f0d92318a16dc34f05b6308a278c0451ada04f428e44e9921614b42bf847510dd0d6e2bf852508ea276428584f109d101161ad85e1008a22e435340459bda1aa46fd86a11bf20b8421382e9174a1ad4126825108ba0f046188945008a520c68c46b585c2109c19783231bda0c4c1a68f91110e1e6c2458d188d430bac6fb86a10a391aa61758df70a3a1e34353c2d51a311a8e1a484ac83d3165c18281e503d227c4a34454b8646152a350c90b0bc11a4e3fd88771f4e13ba344c57f105119463ba917a8c9750cc9b88623a69601cc9c09614880709dc1a08323051e5a3cb468765059a1c6c361435388060d4c6c946179afe52c46bb4613ad76340a2fbc45d110d17ae6b189951aa90cee3c7833b119e46c22f3c53708aa1efa2f2c25d0699178617084268bbf149452040cb819604940918f7c83df47f40f745d3970e2d34bdd8b7c85370c2c000829a86af0d5c09f45c9855215b22e1c5fd0c061caa2e0c69d0c8116f617e8f748ad70f94020838683eb0cfc3de81f4884f15ac2e183038ad60c0c670857f084e32ac054969d0aee2164458891f1971109e18195b319c10c0e2b5813d19121704181856b0f1a338c21385bd17e6526465c44278ad615e409e8c8906360c0c2e48533128a253442a8843025604b4c1781150182048c213907e8b7b0c0c2b5878d19c604f4644832f0b7a333c2c8881d0d8a5f5cc3f45c98b7a333c2b58cc50ba6338c2c8813d0b92322418d8c752d760cbc429885522e6221c174881d0cae2d6c36297d717e5174e18195ff18ea17262b5813d05aa3222181c56b0606170e09e8c888b7b15ac09e8c89060615ac2de8cc5027a322423a85252a96170616a8c748b7b15ac240813d1912024cb5d80e710ba24fcadc8cdf0a5a415416a811d18ea0434819400f801e208a2d5c00f2d8116a60078c1a8a47003c29145a7801e31ca2d0c00f1a0d16360078cf48b17003c6a24589801e360a2c2c00f1ab915b60078c868ad7003c66b4569801e336a2a2c00f16b114fe0078b808a77003c5e94535801e2eea28fc00f172514760078df48a2b003c6e44511801e372a284c00f1b4d141e0078dc68a03003c64c44f18bc21a244ab44d7815235c2262c53109791236039806507e50ffe1fb83ff07e5057639d815d002108466aa820985c232420aed7d7008a097c103815d042606049bf85f90571081e12f804503ca5f5c0c0833f040e0b7c0b5821104125b12108c73b017208421ffc53128a9084612f804504260574beb820705be09fc1ff42078d665f8a022c73b008a081c12f81811986074a022c73b0132097c0f2848d0312084402280ae83131acc0c4448d84be5f5c39d818103ca02644cc97c5252e55e4246815d26fe17e40eb4439a28e42448a5443189e24e2427942618bd6091a114c38328ae01047b7418f8ffa1ffc0a641718cd6135c0b8857f28d649443f09301101505c6130878d0cbe19dc33584d7031e04d4338853708620d244b0925100061b149bf813d059609cc21c81711ada2de412a85e682e308a46bc8d7d16f6095434e8171216108a60548577016e163c4a788b7117622b443c94f504522e0c12786a68453095434e822902e22e1a21cc273166a304c60e8c21182a096c34e87f50aea0ff42c780a9219a43642629446886319ac13084d70f1a10c409e8bfa8863098409a878d12c2494400186c5027a33ec677831b0b1e10c2130c66b09ae19c433b8261144e19ac26b86710cee0d2c13984390a025f4c434939926e1140633584d70cee14dc0e1857b026a32dca35896105965c8c52744398cd6135c3388677069609cc1f58fa900fa1402130c6770cd6135c338834b04e6140413083eb0871140633584d70ce219dc3c681350cbe14042838ba513ae2d0a283c25d09ee141c3a9887b05e9141e1898ba90b0e59acadb45018cd6135c280878d026a0c4c33b863b015209742c38b39069a222448a915b1739135e26b84de8a0304d4338867701522e9227bc57f0ba5137e1a3946889af2354a8744bb8bfe55aa259c2fb280d0ce600797bb1b710cde36c833730760ce2258c4b117821d445aa44b18e9e1d545af44a5acba200a154c00f05510d66280835887271b2c36d8e1a82a3003c0a8434f869e1292107c1e506460e4c551820e894f0b3c67740db81b613720c4c1e5067e05ac16f826303ca0cfc0b58441031606241838210894b30743648c14893b33dcb4e8d18892b0c8c0ad95d913465c1a181c2eb19bd0a461a495ff064e2374a35879f0521044e2cf87fb08ea404c1818405080e17640899615264e61cc31781ae80b70cb4bce400fb01258a4007805a8523167c148400f9392003a138c2712d2d))) (q (ReplayFast.packedGroup 6 0xc4c0468259065e0d344429173110e5f346da802b0696141c00494832da6036c612934f0455141e42a81130e1e57446d7408d811a2e3418fc3132f9902360468044845f166480984750a4a124420391f104130dfc15e408dab660cbc046888522e652cc443917510aa36d4adb96f32aee462405180dd0d2a1d14b1d822a811b0c4c19785e4808b06bc1178579065e02341048044845f0cbc3a98daa84570b8464941af82261c24175802282270d2c15486cc814f044c8a680a722b1044e08987cd0fb2452a089d14f0f9e450a053c7d32291008e0118dd50eaa358418980a71b9a5f346d940a7814e1d546b080231baa141ca608dd3022630a42b88db282271d546b086210455029e0118dd50eaa35841978da90422275cb538c2904ae0d140d38b968047141c9db80230692141c0538dd3095a08aa053cda924a21b1418a80a72f9e3732053cda90a0e29bc6148db3016e094405340238a0e4edc92880230dda51ac31686c5022608d411781af0af215cc6e98dbd11d208ae1708c9c835f0c4c9b8822b1b9a09741a4802b0a0e0b8464e84ad1ba645dc34a8a39156e183c18f82bd2c79044e28380230456373412e834b21aa16e4347937102261ac408488a08227141c2dc92510dda51ac31685790ae6374c6de811311d222f42a781af0bde26da358c3130456373412e802328d6494431686c5069200ac28382e1193a12b46e991770d2a507c0a9831f015a1ac2347c0bb02621bd2011d46b24a21b141158dcd1b66141c2cb802b1852586412a80b70d1e1a3409e8d6100461c6c809975305c22adc64e471b8e3636f2115c50714de30a43a184590eaa3584128832d069251ac9288db30d8a18b418980b70cae2214443887510aa08acb5d81df1b7a291417081e119391d5609e85068e87141c9db8da90a0e29bc4eb8c288adf00ac9a74211862656c442a8887065e0d3412b87530cae0b5406d82e10a020c0c5f38b4f29820572104c85d127e215444382111b5660bc8c49577049a095c3a28695171656ec10442118a121c241758da8808b0cbc189969d306214240518211298215bc022834c84235a743a1888710861d544a682108eab164c6d142119b56537c10895d11b491d0e6d5982f049a095c5c583c1041108466d58509065e0d2c8ba870f231200243a2879b2962036c6d4828f0421011644388552d3a15fc02289551b59011644388552d3a60c4a6080450ade0c4c8b38da28adf097405480448193242c09e874318fa35646aa856f2f16215c46180c9182204f44858c7d298a13dc3a282cf2fda036c6ad810d146103262b6813d121631f4bc588571186216442580a90ade357c06480b1298a1d1416797ed01b65c5c6ad474392161c2427d82e119411c261a582e1299a242c64a8c7d0ada242c21396bb10a645ccbb58c928aaf14442ab813d1ac91afe28180e72e325a92350c5330eea1a822abc55705c2328401582d505d2036c2018b9a8c77150c42945579baa155c1758d648aaf04f428845518aa2155a31cc3a10ba2173c9018015002e297a30dc091218d184e17282d918cd15b640094c106ae0b5a2a2c54505d20b942b645458a7e0b842a245c98c72588a2d0d861278a04fa27dc4fb0f1a036c0a7890b0b370b3c63e457190b6526227dc78d097f0b5406d43e986460d24928946b0c5a07a438842bb8b3613ba06dc0db19d604f42d040db81b61d0c68540db8eaa343418a85a107d2165c15d8cff01b6342412e883e81b733fc2d083e9102a0c545378bfd24a251ac3628fbb01b6340215dc7551a1a34041f482bb1a1216842be825d0af20b84634832328d61e7c928862d134620547dd86c512c20d242cb87fb062a1fd42c781e902a628e413c84bf09f6340c29987750ae256dc09580a301ba58ec32282148ae3216448a87090c761fc227dc4812d7611acc0d94d110a512fe2d082ab1a0603d425f42bb902a1684a358fbb0f3e4944316857d0b2e1fd4538845909f20aec68084fb1a06163c309857108d6214c39294f110fd0fa618a85a10b9234241f48cff0b3213e42bc8d0305c2039c63486bf0c422ff21f4cd0f1a02164c2e48d090c360c544268bfd2b62262cb5388530d2a095c8b983e916c9172668783150b911d562d0813d19d61d0c685890b05c231a23a1c34b24dd1a4e6b08d5912d6358a32cc38521360e0a327c64f2de6327a30dc32b065e343a2e4d7cd1a01169e044809100d20fba148c74501ba1a4a129c3132d7255dc3a2869506aa52b406e948b0fb5081e3a1829083db01bc9e140db8b1e2402007c0db027a003a06dc9cb138a331c672800f01261724b5d825317ea214c42e826322e624fcabb82e90d2a07b4103873b0b4e5ee406d861a8b9327146728cc70ae21c6a2d3ca6f19ce0cbc2c897e51039094e66389c52d76217449f8855110e039c672842705d2094c4ca864105aa07b45fa8cad0d2a31dc12f833f0e760604bdc80b9017609f22c6c48305be196216bc2d70b17162c2c685c88b170b842c540cb8262032a2c5c2a905aa169a2b4c09f061d0b5e16b858b05520b3c2b442d785ae054213ec55504fa009a3a6c3092e9112c61fe841680bb1e3c02e41ed89621d345ee4199a3fe4802074c24103da091200fc0e91a86066400f474d900212c45df875916b91cce39989b88e8f18749b346f58dea4372399c49b0096) (q (ReplayFast.packedGroup 6 0x4b49a789c686d3039c6c343618ece582a1a1ca4d0686045c0908f888687411c817811b1efd0cde19b83f9000d0c86b61812c8613039c6c542f981ce38ca157c6b7055d0b5e08a811d02323e0215ec42705ce0b846cb42af97060bac5eb42978002484ca27841f202509668f49355048108be1c680068313079435981890172278a115c593016e093c36d890683330d148ff8199045a0a94b8242158b860e220d7c50f0a06361a0d6c34502625d02096c6a905f1020e041800681b70fdc353800680e701cc9e1409d8ac6027409d40c987e6117c003408d835a001a02ac369000d01162fb9220804716042bc831b10aa45d41ca812d2aee15743774007808a09640038d650692008c6ad924d2a322282011c02304b2011402a8d630636001c6b285852b62214c42e8927127e26546af8a6f1aae4944608858f1231008e02282591aaa023402a8693008a09646aa808d0046130c02a8d63000e35942c280c923460fa463e40c9808a09640038d650692008c261946b24a218b437182e718fa0c8c388926f06120c8c47788773029023602282591aae163c02a8d630af20c6c2c280071aca165c3c680db02024944a35862d0f161e7c1e78d590a6613e4155808d025a04acbc480a301ba31f40f48323134608543ba963b0c89023602282590b0a001c6b2878d01b6166c42c884b10a6232402282590b0a001c6b2859700aa358c18d8d570b1e1e3406d810128d61e2c1e78d5909f2357c299857d0af21fd43ba808d2b9211a426c887f088a05b41aa8b76811b011412c8585000e35942cb84f91abe14cca3592510c5a355c2be80551ac61fec22b8c112c324c0c12a80b70d1a246c956977880ab011412c8585000e359402a8c7d09f60b9c0114055808a09642c280070d463592003c259008a02341158c7d000e1d1402a88e91ac60c6c2bc80c9128a21548ba812b2b6e55dc06e80a30d2a58ec30d40c984b201141158c7d0192357c6ab802b29660a5c9a791c8819302340228259045631f42c2805511d2358c6ab8a93035d023602282590b0a01542998023045631f400387450192358c18d8579011a251442a9175025656dcabb80dd01461a54b1d82ed16ed023612c80450b0a01542928d5b0a66008c0158591045631f4a589481011a4722064c259008a0322115c0070e8a011412c858500aa08ac29980230ea253146b1422b800e1d1402a8259008a1fdc2c2822b1ac6355c2c98327234e219c2098d552b6a1a542bb83fd124908ae003805504b201142c2875100460c846ab81af0456357c2cc84f884570964bc4885322e652cc8d891c90f16011412c82e516ee097ca8a41af8b2615e40038745008a09642c280550af61fdc6aa95b52dea0ff442c885d0a9a22c423494d70961001e0228259000e358c064c0c90046015447483428193011412c8585299a0152003c259008a03240d780070456356c2c88579063646242528933127a036c8b9884100aa011412c85850b3213e46af978929a631f42198c108457015402282590b0a11d400c954b0e1e251414b4007835e032402282590b0a01542bd802b0456356c2ca84752cfe0374117917b09720dfc24f8923080e001c15e94aa845709648c4893322e600ac011857906360114252900701b630448d1822a835f015412c80450b0a14cc011967f234649bc17680dd18fa146c5bb40c9808a0964ada969480ab03240118259008a01546b1831b035e356c6ac96a510a623242e682d701b5032612c804500aa358c0d78d5b1ab21d3c917405584b2015406488a080ab1fe412c80451ab206bc6ad846b0b2215cc2c280e70192008c0a38c7d29824d3c6af8c11239256cca6983611aaa56d44a28055055d0b5e12c80451ab2039c0d78d5b0f8e59fc3b08c7c835f011412c82d7004606bc1a1c2e718f906be12c8045035e161416b802306860b7406d43438afe0c948ed87f906820434afd868b071e1ef4a1a4339a3ba024a16bc1af0193096402285852b6603220d7c259008a358c18d8d590b0a0b5c011833901ce5a94429885d22e624fcbdd864118fa1a5445c81af00320a5a0d7c04504b217ac0d78d5e867309640228c111ac60c6c6ac96a510a645cca4c8d5685af0964022896b1ab1096609e8258814f5ffc053427181525e9a12cc2a904b225140a8850101ca0b5c8d183392cfe1904011834301b61d14bf386950a020b9428f867304e21fa42d986c50f161444706881686870b3c2804321859e036a16bc50101ca145416b832130b62614284851f012202a403e8f731f060a36be2828c84b3054442a82a90a020394bc498550a2a15dcc2d850884574d3c63e421188ea4d42089c5970685011608980450aad06beaee96f10e45044e08982d501b60bac3c68022808b06bc108822b1b560b8464f80451b9e0cbcb5389d704ae30ac5cc8345034d08ae17081af0422327c0228dcf0c420c4c6158657110a45cca4c8db4842312fc115832304220c54015832f0696122c443834d269e6042115c21104560c5417081af065e044c5a782572d4e0d34648888704b2166442a802309f2193a108c22b05c2044c136853905d6008c339830304223242181c6b914b50966197811306962214443917322ea52c48c480090e1e5282115c2e1008a0c0c1918315065e122c29c8887172a095c1a6408da69e036a022c0452b66) (ReplayFast.packedGroup 6 0x2de41d58b4d2dea15ec42b8851024e03740b3829b057506862d4838d298204245c380b103422de405496f510b2212c06341a18c8a16a4036838d021216641268459098653041818f9303da06b40108b7b2502199c0d041ad970e2cd45c49007128a11741b141ab821216a40368599071a0d0412694f7171206ac09d81ad16f21ae4ae583032aa61f940ec41ad8b520e34a608b87166a5bd44298927100e2dea0d5c5a9071a130c06194c102122e1c18d80fd013206ac5bc89e5109d030e1268077018a030c03f845b0a6e0e9c0e18fd6835716a4036838d298204245c3831b0d7e049c1d580e50c7a2d32084c5a900da0e34a6085990682093c03e8c21035a304c05496f510b2212c0d58009041e0eac06380b10276042417686450a6626fc60a809124061424151c22f1f6d083e18d83410d7e03f4107813a835706acb8b41ad8b520e340d6800900320bb432241ad871a1ae42d4845900da53041278c21063601f42cc8341013204ec10783ab141e06b2107c503085a5c3c5f241ad8b521664036834100fa0e34a60824f18420c6c04c813b2e46093435c875f08b25f0460a82e517ca13bc158806f054606861178fb481330e3435c85a908b201b407e810902061afc1d58a0f078a155404c87b080db01b40d6813f08b60e340f2824d041e16640d0420f80da06b409f845b071a11541268437017602e41078779252e010c2dc90c6858722c413841ad8b56093416b848301124c9400681ad2502083c21b4139858604e426584c720d9120e16b8063035b01b4126812d0a6e120c1c681e503590e9e29b86710d4a07b406d42d7874e01b4096853705ad148e142904c890719c435287310fde120c5538522897b142403f8fcc85b313c412d8b7883430d14ba0813a80db12f4036812d0b560244126807f0b1a14b400485f708b20e9c3b8864f0606068416c96490c223e6a2fbc38d025a16ac2c6852d001201fc0368091049a17bc116822f0b723ed22c6c07f097a01b421b80910b1a17dc5be838f1f9917de12d824f05b233dc3108bfa8b1b10dc25e812d0b56024454986a0897b01b409684370b5602440dd868b0b1a1dd42fb84bd24260a8420087f0897b2d8c03f849b097a002428481011f1602a4b15930f1ee117de345806d04b60b642fb8cf68b1b1a2c03f81bb00da10dc048982b0b191a2e0dd807f00da04b421b85ab012214ccc15868b16fa01542dc8fac8d1704b42d5852d001210dc299982b00fe01b404881a105b228f47cc91d70c223eaa2fbc07f037616ac096843700da024451a868b070216362fb858d05b22df22fbc38f0bed1a2e51a87750e661a2600485091f99193e2d5812d00da2d8c22c80190012040404883a700fe04c47c6406d84ae094412e812d086e16ac048824d00fe0b545998b6f03ca0c8c32785b908b216dc7e6806d0a120e3c00485290b19193e03f80911f8d10de3098257086d184e3098b63059e2d32325c3450b3259ea1edc3db17ae095c6cb43db84ba096c5c241ad849a0d140d6813b0b3216aa0e1c6710d4a0f6c06d8337154e18bc2e1814d03864b82323c1e513a91916ad18257049e307a31bcfb3075a3ef2307cfcf07723eca2fbc0551f5d17d67e68fcf07663ef22f7cb7b04b635e2285c50b18b50e9e12697d280430e9c3718020808f011c21592968bd72d3412e94c1084d1796a608d968bbb53042c245b3807600fc2de43ab8756094412b8b3c8b4f27b460f82551b2d0e36514838c8b472e0c5bd86c91711166e641825716a916365b4825719e116162c2825d04ae2ef22c2cd8504b62df2144c1410c3a13ec342886b10e20a249fe458380d24c922c0c041070a17149c2456b8aa21b1a1c3c00b070d15762d383368aaf431c9ed83368a9f01fc7bd454d813a02f21acc0e706b1152629b89a483874a7c0e14225a782089424445238e6e17d2112c62d04491486286838f1b0d147e189825d300d145e2d1882682cb15ec0b2438d8a2e0e3412a8b348a2f0e345c143ab982e093c5be436b87560daa28ac3ab26c914461d58522872f0eac1cb43c387564a2a003c3c3000d0eee1dd8006877b0ef400343b98772001a03dc07b000d143629080068a13143400343b7876e001a1dac3b5000d0ece1d9800687630ec400343af875e001a1d6c3ad000d0efe1df80068a0f191c0034259a3fe0962089c26d022509f61a0827c8a03098c2c6439387261dfa06bc59501ad0cf617e833c86c3160c1b044fb80b21d1a27cc3d10c9512ee31584ba866b175c19a44bf89ce234a14dc301053512e62fe856a895b1a24154445f895a0aa222bc90b05510e562bc839488a3063c307444d85d210de17082d51695104e9cf9857066d10062fe866487f3005c2ee414f8012053c00143f7884e5eec6cc43f388a2152422643e9a5ae11d453b438f8a2e001a17fc0092a06000a0ecd39524460b0417e8936837f1e844b341078d22158a068c0d1020e14dc20041078a6e032c3f840d181a200f4abf80eb01e5032e1fa80db08aa4f6a03fc07f000d01d6324825b05fd013608393ba800b0e3c02691f9078e0f24002863703b206fc03a80cb127610dc09181251efe577c36e40cb81960e3e8fc83c7079218dc0ec81bf13d60b5e098893a819747e41e480050c6e07641c782d701950e3e04c930f06e6056c049438d84ae096c1278c1c86ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5cb9c421d82de09340e9908d043a119412685b9045a018c99882a1026204dc52b82430e9a272a116c24d205a09142d3421d827a1192107c16f0cd219bc232866d0162083c0ec813d0b4d076612685f903b1083e0b7820f0162171433785ff049a074c9c2866908ca17e42fd93c5043a0764994421d843a02c4126816f0bfe17f4122822d18ba26748d18426845b1c048909107225642a2107c5c50cde05bc2ff824d03a64e143348461081a11942fe85f90bf6178c0cb821d041e16e488b90fd22564282107c20f22060eb488e420f841e43b484a946d050e586a107c3ad090e4264143846683eb01841cc41ed83da43c47d683b521cd07b60f683bb076244320f6cfb5075a3efa0ecc06d1555009601284df2651070e3c787a8835b1ca40f680c88357199495680f18b8a03c400a9200834312d46b941998a6e0fc20c5c5c50cd610ba0c4c6171af5059e7e8911f0762441209fc5690ac50426a9892c681e3171c1be840a81af145c41240cfa25e43e41dd8fc6814f482c0539200817717d405d83b5076e450a063cfc70762444a062c1e50646590424a40c3883e4ab205dcfbd2226446c2dc83bf2231004612f8010816b09dc343818109a65d94043933d22f102ce1eb83d52069004639d833503020044bdc82b90cc2268a036c2fb2641004e4d88012809b17a401985148027116c09f40078026096c12b813f013201b41268007009a1d7c9a780b51b3215fc5018327016502d6a6080d6809b001c09f80990026095c036824d009a53040618d7d269e02ec18b8c8c809b1a54003801304b6095c04c806d1b321fe4360934f09e2109cbc58859058617ba003c099000e01b412695d110ba24fc02680c5269d013600395d110ba24fc42c88b10026095c05a804d0d2a1ae418c8c7f04e2320205ac0071002004c12d825707ed01360038481027e024c009807d04ae093407397bb12d6322c06780911f05004e09f800709020264036824d002601345c395d110ba24fc05a80c70646174a063c1e506820c3c062d4af0ebd02d613b97bb169901363fc857f14060c9c9a78b4d2f062164458804d01670cf4409404d83ca1fe49a797e116f21a541388b7a8027097404c806d049a004c219934f01860aba009c13f01320974003824d0bc2530453785732d76214c42e9173127e0b845b08b5f16a60cbc2c982eb103a2d74b5c97f310361b143a286950f161c9c2dc87ea800f04fc003809900da0934009858501864d3c172859a802702640f28599000e01b412680130332013408684ec809b093403680990ade024403e82570012142406282e51901004e04c806d009a004c50b89c6809b09340368099009a14c4003807d0af61fd42cc825b04ae0024078858f0212290c2bc80b3016a12d427880a92dea0ff44c5885310b2217443f8695116224fc234875f096246242b183670e8a61ca05ac5790a6215ec40087f50b320d0422a84f101525bd41fe885310b221fc42588b108d2031c258935101620d9c3af813b27824d3c3c440b38af2163c3fa8029118e115427880a92dea0ff4429885910fe212c4588471018e09c425880b501661a7c44c8514821316644df40c386820c043fe80c281e3166412b89bf0bdd0316117822d1f6a16e47db404d800e096c12b809900da0d0412681e5009a366406280d785ca323205dc6950d7235c405cd5b128ee09c2026c09903ca01b41a0824d0ff21774a608a03046653341ae934f04fe1af44248a7b031647fc09891c301ae42441624007813201b41268007009a02e45be8b870ff20794a608a0304664d3c1ae97e1171217ac35e8b79062e29ecad880b110a617bc2d185ca817302e40268599000e02640368341049a0794a608bc1176a02ec50b8533001209644df80910a1201fc15140bb800e013405c94c112b502e612e804d000e02642c28bd90ff253341bf404d800e026412685350a7607942078150800f001c1548544800f042404c806d0b32013450b8009017210cc05d8b83169a0c6c2bc887b292a039416c885910ba1904454893f0e0a001c22a86f2800f142403f8007045e17ba05dc25d0bc102e60048533137e024425e404d821201b404c8b7d08660b842cd4013821a07d4b8b80b9017616742bd852529560134152801309ba03c4a9e4109813201b4084853f16fa2e140b38b83234621ec5a682d9269e24a40154167849a01b404c834103ca468c0628b4c82130264036824d02120bac1ed410986820bac0f282e116ba03169a783232c82030e0c4875e813316a41c685990132031400481090756030c17586448187030c4df82ab0122142444d4109818a002404c82570b520e34a608251168e01b4ae88503085a215c59888c306b20d443b08644818b026412b85a9071a53041288b4700da093406283ab2ba2217449f95b90c8a22e452940998b5201b41c694c1049a04245c3831b013200240628b7d2ba2217449f81670a5a522432241678b5201b41c6824d0132002406297172f8232dc94080f5218d031608697170b320d042bd85252956124423a806f0c661ed4183875f0a9902662d48599071a026428485030a1e116c1d582ab0c8902662d4838d298204245c385990356191404c80c500fe56dc42b88c306b226fc1d54099835619142d4806d071a53040848b87063616641a081a1027603f404c86bf05ce) (q (ReplayFast.packedGroup 6 0x13720afc48303da14ec27b809109964a740b2803d071a073c84f830f05861abc086815f050e0a720b2d29d099607b401e853b071a13dc04881cf213e14fc18782c30d5e04340af828718de0b5464140f187061c5c0158475071a0d642b180f1070a19940058164870748cc1c0818707061714acc80da8a7f01541c790f08a770e341ac8a0c8a2f1424117910c89ef145c27b4537857614d619a830e88770aec21d8559061d148e6cb96a709e10a1e1438522852b1a0414a84f914cd14ce1c68553061d149618998068a2f145c29290f28a5b14b429785318772446a297c3af075a450a296d0ef089a14ae1d991008a4b0eb4887451789ee0ecc1dc90e682cb0d640b2800d1261142e6ed8e1f10f63862282c2bb235108461c6821084930e3412c821b049113ee22c92d8898b11d4262421186b2084227cc5fb025e1faa27bd0f1221a0ebc8934241affe4c8a024c241009108e611c804889db177c024407180e20122012c025009101ee03d804880a7014c024415982b201220ccc199009113ae5088048844b089402444e98a92012226fc64b009113762b5804889a71794024402180420122265c6c7009105960b28048898b4f0402444bd91360122065c0cb0091128e32880488033006402440d181a2012224dd1df009112669df8048891312240244495a9860122248c9a500910c0e1818048829f053c024411382260122241c551009111c632c804888df141402444678e660122155c2ab00911196274804886b70d6c024445f8bce012222dc6b5009107a60f4804882e305c402444598f7e012222ac4c500910ffe1ff8048889f13dc0244391872201221b6c36d009111364458048887f1cc40244135826a012221bc565009110be3878048885b26fc024441194e20122047c08f0091103e389804887ef126c02441e383c601221fad17b00910f6ec348048878b455402443b1ab9601221d5d4c500910e9e94f804887334acc0244393a3ca01221c6c59500910dfe292804886fb14cc02443718a6201221b1c52d00910d76295804886b315ec02443578a6e012219ec59700910cd62cc8048827b04f4024433188b2012218cc45500910c3e2dd8048860f16dc02442d98b6a012216bc5b100910b0e2bf8048857715f4024422d845a012215cc5af00910abe02486310afa156c21f814c8553291402441ef809215f431281ee854b397c3cd8d4e854748349934121adde0494484411b94d2046cb518f8c8237048408d9032853701a49e1420f841e0122144c5b9009102361fa808c84ff00e4a0740bb817601220e2c7750389096634080290cf1095e29793df089d059e3d197d882a319a423740f38f5e566a024c04913620542024c1670b15010e90380f30092010c2de405980b24bba0dccd750b125304193857f2b66476c6b4869512aa362c0dc859304e222ac459917310ba56c4177881c849f5bf4adb424388d6140c392424188fa1b1a11cc3272986476c424873712cd08d6128825d18b908ce8a4912307664532116c21d043e222c1de9142843f0efc1dd9100843b183c7e6421b8d0200a48e0420f8b7203220ecd06f099644920e9d1cf266105ee1a4845e80f7019403d4177802205720b7c591065e4594a6f416786ae054202fc20f21fe017c7e641598af614c425584990952606209fc4a328a1041e09f810682af1fec2cf8562828311343094137883e012c956982680f715ec0458a830a4a2832012c6250d0219f4a3d812f004900a601485fd0cd219bc0a8807b039247e4063c0c721f101ee01486690cde19b40cb85ff213e17f42fd85c50bc643e485e95230072055c42f86f900f600949289329043651b488993852576033a03dc6f90bf644fc2fc91390bfe427c0a085c50bc6423489e861d0d0a13ec46d90230e5e0a948a0911309d61a0a02bd0c9219e0eb486e4053841e04da014c5fd0cd219bc014805308ca015c8fc820f02ed015e7d190b50776015a029c6690cde119401485fd0b8a07249c2805300af16e485f4053a16a0eb485c40298b8a19bc0ac82a50cda19a4014908d08ca17e42fd93c503b2050c230840d0bfe17f42f1819700a601ec0bd81671fa63ecc7ca8fbd0d0a00e4a1f885f10ca1be402b921102de51b20bdc3312126018c86790c9050e0eb401c815721ba2194bf59211082240ea03dd0e503a23f52029c07700f6059c02991090762448a029c0530bc605ec84b90ef287e217c37c929125f2442c153868282f7014c0a183b12242427430e8685287e217c43286f911b648440bd816f86e21d2c1c941598cda19bc3348029211a07640cb816f0a9e17fc2fe85fb00fe3f4c7ea8fb31f2a13ec01c815882df42342fc85fb0bfe17f42f18331212605bc122901721c24324872821f21c600e4144850a805313e4334866f005217f40e9820f8c6e0ed41dd90ee83a711940bbc5b9026f226c445805f87624462014c05f0cd219bc232813d03b2171c2e293852c3219bc2fe85b90cda0cc409b805902de17fc2fd85e3032e086c1a382412cbe424cb9c802924ca217c37c888302ed04de80a900f075a404202fc6690cde11942dc816f00be07642ff8137104e4ca411a823903a6537499881310db107660b786690cde11942ff85fb0cda083c10e813d0cd219bc23285f90bf617fc12681d30cda16e4119822d03b24ca2119c24d00c6) (ReplayFast.packedGroup 6 0x13948fc813b02ca295a0d5c301061a1c72035c0130662080403581aa84030cd4198801304021c64906944328662664259813a8403004c10f41f1835617d20f3c0290fd5061e0c381ad86fe14ea078c33701e2036a0b9c475029f09241d740f5832e02440148197045a00a414a80eda886017a069c0ed090e410205ec02907b5025e97680d32cc1008604b86b3067a10b4a3580f5097e025c928870d0dc61fec00980210bb258ac54180bd118a1ae40f840f5812e494438686e70dc659141a4946b067a10b437587fb002604ec65b86b3029a176439e80bd118a06b416c961f0a9902f62108388813b14643d34097812e0cf433380210cea023c09e812c812f025c1ae833d085a1bac3fd946b0692053c09d82d92f8232dc07a94f9013a02f40318172829f053c009872b04de1c84371808f04da079c22d88ef0259079e009872b04da0cf4216946b097e025c1ae826f0e421b8c3fd808f03e258ac0f384ef138d07c619e87fb08160ef20d7c2e705c235ba0a7c0130e5607c410081fd0ada025c1ae87210dce1b8c19e842d0ff6023ca35834925da035c39f878322c205349f995ef1331025e009872b04de053c926808f025a004c19e87210dd6053c9268483012e51ac37184730bb1053e009872b04de0cf4187946b0822078c39086e7085a023c2e4814f2ca2588c1658367074e515406d963d26ea587c13e801d01ea0a841ab81af083a2714829435784860bac1708cc6811f004c0148671011e0cf4208896106da0aac2e4843e837f594490c9622811f10fc0148013011e0cd415583b10906552c338835683670cd415540df8a22234428a408f8052023c00980df03660e340df850081bf06cc1d480df04c619c40148013118a20e4b288362875319c41bec0290fdd023e0d986710052004c09883a915060cd41d882ab06fa023cc2385c90dd215721bec0df06fa23121d4c6710052004c1d097270752240c06d83ef074e4de413385c2872b32dc1b1437d95060d8e1d38534836700a40098535005219c43f7843f00260d6415d81b30c66155c52a836304da5b721b1c0290ce21fbc0098359057606cc1d4863314aa10fc2e483632e420c1417d855700d218d4969898c86c700a40098671087e155c136928086af1fbc3d685c8869f0d641ca42b985724462194c2b9223214c487742b98a5e0ae2120c359246504262a28ff4803700a4084801b04810b161c68430857314ac87f429d8f1613b2113c5790aee37720c4cd7b102a00240c49483200e0ca46779193182907ee16a8d2082fb0b0c1d041678ef603741fa41158052116207cc289226900d619a813a80530a2401a836306ae089cc2b80f9018e089c0fd80f906ae0d8c032892f01224c7c1a081c90052198424d8167113d00d607c8227053a0d5c04887e506fa05f44d781cf032e04f41b1800930ae1f9c3e58035022a410c268904e82fb089c14e83570122073c1be81d302f90a761b18357044e615c07c80c6844f03e41ab836306fa089c06493572f92473c901422786c60d3c1ab80f9053d07ee16c81fb06ae0d8c113837d066a18e20fdc289044e0a741b181fb069e0464738429d844e0d5c9ab41fb86ae0d8c11380f9080e0d3c14481fa844f0d5c07c8289018e0a24113835706fa074c4bf42858512444a113c28901f20d5c1b1837d0f9604cc15c809124c6296449781d3032e00fc84f82c5044e1f940e493ab0b660b02113c29d044e0a140548ff71fda48547f842c586ae0d8c15c892f06fa074c28d809085730a2420080f985120b141ab837d08ce03e4164927700824dcc04892630b8a171c30185c304ce1c849b886fa81f30d5c1be944f091e4b4407c983d06ae01049b982b924c604ea07cc467091e0d5c020926325a20df493b860306ae01049b9944f0512427c9b891bd0e0e022c21380f91b75123e2338289058a0d5c1644471858e27aa233c37d25ee12e414488a4858b0d8c1be83570589101e1b1835730ad00d683b902f20d2427c83c872f091e00d2200c357018d0ef616c8562876f2a547df43af86fe0cdc18c837f04390e7e2028407029a0e7c01341f38c4a07ca1d0c38d06ba0c3a1c0c9a307b50b1e3b18272853f43e4163913482b304f40ac41fb9f1241cc1de906882b307ec1bf837130ae0dc414481590122031a0fdc28902b20dc4048837d06fe03244e3812d068209dc94c94e92d85056609e828906fa271c1be81590259035e19e80d682b3056425584a904ee0a7c1b8809105f607ec164d13522260edc7e341fb86fe0dc494c92bb1f0a0b220acc37d03f605644e341fb86fa12a41c084ab070e07eca0494cf02590e1e15089c687030df41b886810bfa19fc3128f92858f0ebc88942a585862a2202ec05d0549003e17082eb001d04de09b84008447164ca42412f86c60e340df84052a4a04bc0a641ab8e2e0e340d58471001a002c90082230b8a0e0424f8466835706ac41842c5a4060e842e28386839b5e349be81cc81c3038416341cdaf1a073416240e9867e03a206ac47501a9153e8978fc7076a444a294c3590a51152681e83b920910d0e8e783428a8b3fc41d68fec8a7f189412c421f851208b210ec21d043e450c1de90fe8a2f1a746b944418586476a19cc2c306710a768249043075e40f2143c1d50259059630f82fb0881057e0f6813d0a2e00240af808b00ca))) (q (ReplayFast.packedGroup 6 0x6e00183f911d2473a002c01b00a6020c00d813d003e1a2406380a1032e02f40128681027a006c00f80052ae218ac018842901e900c601884f5081e07b4c1c8131026611c2063c0a1032e007c05e80310036001408780c703d9043e00d80050142065c00f80bd006213d409e868101ea00c4207842b078a578c191810d028102f600d801f000a02f2074c509001102f604185f48143006c00f8005014202f2063c40f253a60e40ca40bd801a153a050c01b00a501b618c81388037007c002801b041e0a2409e80a106ea006c00f806d060602f40fe9677055e11b205ec01b003e06c2036c0a1005201b2050c01b003e0014164401b827a065c07480a102b2006c05e8029018e4bdc1c340c781d2065c0508005003e003406340bd832e00a40878681005202f2087c19702b2007c002800d0142513c06340a1801a0f8405040e98052065c34080bd827a01b603e8319003e1aa40cb89c700da09cc738934e80db068c0db8fa50976223200fc197003e0cd4940813d017a04ec1a0806d005204b2036c19700d902f60cb809126f20ddc9cc83990d72065c059801f25024e6409e827310d102ae01480bc8143023c32d86670141007e0cb80b3057602441d08197003e02440598335068a02ac26f813b00ca12149bc93fb06ee10f424d856101d2079410182b3021d03a61f6843a81570cd40cb80910156065c00f806327f608c4087406d80a6024200fc06d003e01040cb80050166024410c80892e460f8c1ba824500ca0b7c28980e902730aec1d040e9848a002409c80e92d5d01b600f8041032e0864b91864c803f04f40cb80b3003e10f43bc84de803f065c00f817900da018c9fd895080db05e4122806d032e007c4a8820b068a0d7a0bcd33b000a065c059801f07de00a40bc89c700ce4cac9fd82a106ca18044f1827b301905e60cb80b300ce4c9424d932b27f64cec002801f07de05640148237047605e42b082a10c024d840964179832e00a44e3401f816605fc00f40b38632024200fc0b3003e07bc12281790c560cfc13041ef8ef2126c2ac80ab012102ce04885f9151a02ae1f68490803f0b7c28981ee800b007c00283c900a5001600f80ab000a07fc05983930ab212420ffc31905760e848f440ad866a1082050c2bb029a028433d40ab803e0c6405580ad0c520f541c040ad832e160c0558005003e0c6419b835d04dd02ae0cb82fb000a007c1e582bb063202b405583c906ea108c0ff826fa3d240d20ffc38d2eae0e740c789a6833b0aec0a689a31f95014619a8562800b007c0028319057618a41e585ff029a10142d6820b0935001600f800507ae0d748f4846c800b065c0288319066e00147cb81fd03fe532c248401f803e06748fc8197301611b20cec01f23f2065c0489034817b056429e401f833a065cc2b8629071a02f42ff801f001a096400680f4817b19fc14a867c803f0674905800b002e615c0cb801f2b06126405e839f021217ec13783f7239e0e1a00fc3a523f2007a0cec197033a615c1c68300833b065c17d830d033a18bc18282970662513c0fe86de852f4e6c1c682970679067619e819d083e0c3400083c5014a04f43b88197001a47e41398345058d067618681970576067419e944f03fa0564a65830e867b065c17d8331a3f240d20cec19705f647e40ff819c861b065c17d91f91f2d0c1630185da86034c2c14a892a85f701a49c3429580520ec213ec38f208d07b61f881ec84b70d7426e42419fb640140609038843f0d640ac830e843b57fc16a8d1c84270b74a09420184b607c605496fd2df5076620f8563018653ea0e1cc211afa36844268d708313076488c4113843614fcb0a41098c520962070c1c31a361e6c6ff40a796ce21ec5b9406b99de33ec3298cec803304f400c82eb00d635fc01080a700321f2c084853d249a0382084c06b1afe029c00c87cb001a056408980e080d715b409e806b001a0aa4084801880d704f400c81f1031215b403541f185d600620c4c0a706e20564015801905d61f2c2b6826d1afa468c640818902b626ca0d5c33508b1029e053800d00320cd409e842d08b20426175806a814f003400c87cb021204f405384dd021a0382053c00d02120aa41c683b1070611bc00c80cf0f9601a4a3a80a68213006400681ab30ae07c429b81ed05d604f452c8d67015204220f8c1ab001a0cd418783b1048106ae19a800d061e0ec41ac80f107064e7c27b4019835600640f8808f005200341008383066a0ec2100c1ab001a06ca0f8c08f005200341004019811e00a400682a900320e0c0f8821301e251d43f74213801a482c1d29443068507c60478029001a07c2100c41303e313dc36881ec835706ac09e8d7a835705942b68e1e82cb0b8465d82e9176614e44ef406b9aea25ac6be4053866a1242009c461001b004c03f8013001a014c136809080a70a24009800d0e3e0cc401581f104390036009800d00d60a2405d806b001a0a2400981652892014a0b2c33100261c64109921300a501ae0068289027a0cc4009809114b201ac0b287191209059600983310a1200240c3852c80d7004c1988a5900260244198816504261c640354165a426073c15c406baab60ae2006c3070662004c0358a590e6a00fc00682fb060a1c72006c013273e0cd41988735001a4e142e7840b14b200fc50a81ab0ac6) (q (ReplayFast.packedGroup 6 0x24676892712c25c5c0868d7301624cb46b3838b0d920fca095c6411ae1049619287f90fad03fe09e82c3024a34b468f8cfd0aee02a41fe80ff2d39049609e80e119de04f467680a90aee049417783fd015215dc16195b101ff216445880fe824b0ff416194b3128a22b407fc9130835038612e8313065e5f34b538d10814f029cc418cf6814f001c07080a9014e01f4127852519f503865b382e919d9033e6998d1310f634c2005c099037a03fca2a800b134102ae0708264813304f404c80ab019e0d14095800d04c6577441c8aa708a1033e05580cf07aa049405580cf07b20f540478099001a0d1401a851d2e2e014c09b82630c8d04de05580cf07b2003405f4125866a02ac2168131009e350409040cf8156049404c8345011e04c40678231026d033e00680cf21a904de19089c6824b02641318124825702ac04789c6824b049495e800d2fa5049604c8345006a04949cc812b025f0034434412b84c60262092c00d03da0cd40068099068a00d410f860b218d01bea21920b00de00d2091cf850ee200d207fc00d042903d6006872081e300a491989910fe103560738e38813304f406a80f501fe02641758b88813303fc05580f5066a003407884590132006409182eb1669048e2c9884d293202dc36d8945038e215417896a505d62e1c087cb7d096a2de207fc0f5021e035419a800d01e211645ef8b45170a03fc5ee40f585da03d208ed173065e164c40e81450d9d045e6d081a11b1503d608780d505d2307c6cf80f51ade08ac00c40f5866a00340788459021e035408b82e91b3a0c6c25a80f51b0d045e03e810f01aa0cd400680f108b20264048811705d2003460f8d9f1ade001400c92e10db63f1208bc0a9049e31844eb8d9c821f023c05540ff8ae20062078c0f102b203fc0878b7d12d615b45c3410f85da03fe078815900521bf46c380d501ea0c6c2698d9c81eb039c2b9812b151e214a078c15900520c4c17582e9168a2efc4c9865681db0d6423a818c81d30cd42828208815702440068033002a00a405580df821a04b206ac00d004251ac0488033002a138405540cf827a001a063d049224e045c83940bd92c203a204ac329005a0052045c46101e1022611680ed0029009e0438085004d020e23a837f00fe143428381ad04923f22034c35906e25722033c3fd0891018622b898e80b30dc4acb405788d6140c249404d97be0ba46cf403f85aa349a01cc0d5099500de00c8d78805f00541e9803f225d005601c802f002a00dc018804d007a1cd408e82890571013601780310512013201cc02f051200e4027c031009b04744bb4039806e02440e793ab007a00bc39a9373274e00bc00a80310512015c08e9119089a428c85f912b204d00be00a8037012200bc9d581cf039225fc998806300d2444c87c909f21aa42f48959022805f00dc00a829f00d24cc44bf401b842635241758cf6802b006c00a897e803700dc020808b002e005401780370082022c3db80150036066c014935a805f0aa4abf4015851200dcaad8041006202443db808b032e00540338307005e061c9d79213070a0bfc28481010c0e451488c90bf21464be4119886b10c217c4ace8ffd261e4152017c0370082022c0338091032e4dcc3db82892ab610ac01c802f098626241e2803f228a446481390bf22863ff485186150be2217c37c926900b207d201fc11d006100be18382d7006e01040458067009e02440cb93730f6e0a24aad803105fe00fc215802b0a12040407f9119217e3ff497c84d102860254435914b105e07640179054807f409c264901c80730c1c16b80370f6e0a24aad84b913120bfc0158509026e25da01bc1210512228a019c54f019e00cc8979135077e3f1a019d857071a0aa418782bb246500c6770907b001a00cc18c8037210200c48378629241a04241d29857001600a47c6838d025e404c83f83bb304e41aa018d07b00660c6401c8f8d076a00c201cc037210241ec01983192756419c063907f075a41aca2480411fc64dcc0609008806f41ec018907b00660c641dc83b3077e41ac83787b71f1900ce063907f0066048c81940338066418407a907b021e3e341e9906f07be41ac063907f017a420401e8039043241940cf80368073043c7c6803320c203d483d83d320de0f7c83580c720fe02f48408197006f1f7c01c86150bd2496490a88fd0506476428a8481012500ce05e908101ea41ec0878f8d07a641bc30a83df20d6031c83f8033210e1f7c091903328b20a640cb81c124b2419414688fd11f601847f191d924d2013428183968067043c7c6803f017a420407a907b07a641bc30a83df20d617a4063907f1dc21d143ec8487006640cc22a8037111e0dbc06f8891032e130c263926905ae0c1c04497712e46422400a804f29f240241e18563088e48e48424033817a4204063907f0fb203d483d810f1f1a0f4c837861507be41ac09281970382072c0d2906520ce00cc74a8082824b02f484080c720fe41ec0878f8d007e086483280f507be41ac044801507a641bc30a930f1fc600cc0d481a4821f031c092907e81eb41ec01880bd21020ee41d983bf20d641bc2c08f8c817b41ec00680bd07d61182063c28920f502f683d800d08c20f9c09040a1866e0a6c1f740839fc64b3c8044031851241fa012c4d1098e41fa00fc9f706a1) (ReplayFast.packedGroup 6 0xdf2000c001014d033e00080ce81db0cd4076408b8002022a041c001010500fe000803e82e700040b9401b8002006a108c001042109260008248855f000429142ab800214fa150c001066a13ea14fc0010a15045619a811484730cd411c41138002044a12cc00104b10a6e000843885330cd4274429780020af2083c335020d0a5619a83e88437000410d428d866a26b2143c33514c109ee19a845e83d300040f4427380020b6a11ac001046909be000849c81c70cd4071426d80020cd426a4269866a25ba131c00113d903de19a80f684b70cd421a41538002054a129c3351ef108fe19a9548847b0004848423b866a497210fc001237d086600091bc842700046a6420d8002366a0fcc00118bd07de0008e3683eb000472d41eb800235220edc00118b5075e0008e5883ab000460441cd8002352a0dfc00119ed06f60008d84836b000469841a7800238d20d2c0011889067e0008c1c831300046cb41818002109a0b5c0010ded058e00084f082b300046cc415584fe428a0a8c001065e20744a2894d2eea210c213876b08b9053e28b8da0829b0004144831904b2023e04780888223000408884f0827706f421981c0825b0c4c00f405b86560d2c096805b1aa203144e5412f9446353a088c2551825040e000889281eb056c3bd81248193000471982f91b2e5aac62d40c386ce066a060c327086d02ee000868d0de1026634a81ae80ab015422690f8812b000423a81ad029d023e31180208113025405d407b86e60c643fc97470476159c0524073845e142488c405daaea1db4b5b86ab03ce0b3400b4021866a056200ec37104d900660158017866a0aec187801500f6431c0618088801b01b400a400b86ce588a000c00b00020d140d3400184e6002c0b18189027607d40008099001a0604098810d02063e1c03981eb0aaa009c13183ff03ad002e00580a3000204c40cf812e80170cd412d800b000204cc0b1842d027602640068017091a0864be2819f02a2044410f81f503f208340b585d508fe109416c8f410ac5005e19a8163085a06d40cf821e8017067c006816307420d7409d8021043e06941cd826e80071fe453a4001801600740b1813b033e084c10c840b03ea087c0df82d90006094c19a8163027602641a280ab047a075400086050ac605343a081f6800715b400581630276067c109809903ea0084137862d2f820734006801701ea4f0c00c805d0005002e19a8163085a03d40df82d9033e086409d81f500160a2c4f0827b042600841a08155057d002e19a80c10432058c0cf813b03ea10b404c81510016032409e81630276023c04c828702b6272a064c163027600348f393ed0191030619a80f502c610b40df82d9033e087c10c80c1150209ec0b18021027607d41098155047e087c04c81f703a903060cf8163027606fc07a809901820f5c8f481da8183058c00c821901ea00840478099001a15b40ae80030f860176146805c81570cd4134405d82c6008404780f50f8608640cf821f0d2a4494001858f02c60084047800d015601741fe87f50aea406c865906d0182133ca23428d806213448a042198432058a145c341006909ee19a830b0ca9096e0068ff8837f0cd40df800d061e03d40b1813b033e087c0fa81a5060a18bcb1141a582c604ec00683ef120606920dfc19f066a1744006830f02c603d409d81bf043d03d60cf8335001a058c1ae848309e603d439f87b504b60e6c09d80210132087c0fa826f068a00d40fb93ef03a903d61458163001a096c1cd8099029a054419a808f02c6003412d839b06ba120c27980210f820a2c1d0813b03121bec4c080f5196e069413d428b866a00340b1825b07360d7424184f30276008404785d70b8e084c3e0818913020e5413dc02f066d018e03180650069058e0cf800d002a04c443481632fa509ce09e808f1395010e17e8042837f0d640df4139864e04e2137c00d14a909b618c84b481d311d4074421186fe08420c5c371031503161a380c484cf1304231426585860a2a0a8c00d02a1098e18c847a84c30dc44fd4253801a20e2122c029244908ee1ae8982846f0b0c372423386325efa0d3c1a7013102f609e80bc84630fbc27b422d805213e2115c3590b7d081e0478206843f0e4404c42198c12026210ac35d0c4d084e0068aa684130b0c4aa420386e25d3a100c029265907fe04c8bda83fb026433d41f5801a1ca20f7c09917b1076604c8b82839702645de41c781322f5a0e0c0191a4d06f600c8c3c836f006470d41b1803238620d7c2c312d104fe39c813e83530dfc26241a586b248620d1c0990d01068604c8272833f09b404c419b86b212da0cbc0290fd9065601487f0831b15e4129413985861b4a047c335052a023a078c5391995023e19a800d0052023c1558139002a03c43f7934b065106261338098830f0fd41fb837f06f60f1c3c4803882ff01f41004179866a00a42af83a3031d05662488014828b1b248254143a73e3efa0a0c0191c39042600683d1021104ee33a8098804b00c40c484c9004a452a09cc673013104de17281af05c200a46b88b792cfe1d14b4d412b862e0a0c6b4978310ba24fc36a81370012007c3a2812b0b4104de1738d6f058604ac8ed82fd059e5b2c676412b8d2a039409583ab0e8a20240d78317005215b4aac84f11ad25e0c00f82cf10a6)))) (q (q (ReplayFast.packedGroup 6 0xfe015803105d20b8416a81ef0302100c0e6400b817a002c18c802905d20b8416a81ef0302073433b88b904ee002401f81a706e62314122403f86265a1400f400b863210340148579003a0b840c082e905aa00b40fb81ff0426039c33b88b90d8600240fc824309fa002a016c7f5062615c401680e72d7659fc32088530eae1d2c08e402d839606d40bb81a48043003c0118001007e0a6412e82e1062a5f3405e8029027a00ac03f824f01460ba416a802d004201cc0868089002e258c5ba822d0cc201141e084ff071e12f2016c2d505d201fc05e8029027a050c004807912763efc086838f12c62dd40168d3480f302440d681d3008a01de073827c808b03c469a403f8046003c00080bd006200a409e83132f9a0a640108073021a1a62000c00f004600c409e803f00120004aff8073008a03040b1946b0f4a57fc1a49251027a01dc126825105aa07544c582e10dda1a54089818080ef058c2ba87f502e257fcb53832d065609bc0ea898b05c2214c46c86950302150c51581b4808b0004007813d004600c401f807305964944004804504ba0874189817124a21b14aff857922ee0b8434a80770656161c63588d90c1a28ac1b38243019d01de12e8579231a1d140ca404582e21b14aff802907fa01143a9969d0aee147c17b832b05ea214c26d807711b2292c067404584ba5fd2000c00f004600c4000831f04ba011412e80791c0215e41708cb1051e10cc3a28527231901e612e96a7065a194c63282e1086633a2000c00f004600c40b18001015a275c0fc815d05d207fa000c163027a003c0118031065e000417096a70302001c2198539046900060078023027a00c416a8163109a07340ea898b05c2000434a818102b645ba01fc961007e22e403c80af01830b540e640af92c222e40b180ad0b260cbc2b882d503aa262c0a896a7068a079434a86c5049a59cc12340ad85aa084a03cc25d063e011602282d50ca6347a01fc961007d01167008d5306565a9a01fc0e9007e0c4cbe682d2807f194c18997cd05c233a2019c9610052414482e9059002600cc82d86ff20ae19ac1e881910f0d00ce10f82190f0d00c609e8457022a56cc009865d0756113c10381af0e8a173c32f803104ae0022018c695012600a401880e929da00cc072812d199500ce81d9055040a140c7ef80a91bd100c612e80e8805b1dd423a84a3139a14a4a56802b04b602b43ed4023801e00c401995b3004600b43218045110e45d442a8029007e5bcc0c6801d01ba186a022c31305aa05d412e81c0807f0c4c01f825d02ea221c42a96bb03f500b617080c0804704f4ad980310626011412e8175110e2154b5d80af05c245d442a8029197a32ccb798023069e037403c90c7005a013a057c323051e122c3ba8e08808b0a9c0db82e1030204ec219853904a206840224033801e00c401982a7015e058c4eb82e102760602057c13d001e00c4019832f062609743a98175150a2214443917310aa5aec6eb865d142e089c6ee800905c260840a5859102de1e542f68697103a18641254033807e0b54070403180620504aff803e8063032417080311c4632fc43d83231bbe0b54696853904ce00145db403184ba04f44b095ff001202f40199371006202c40808a251a2100ce01489612bfe02f4019813d0012097418980fd015e01dcb7295a50a3e1afc06c8ca300d2375a057d5ff12c258ac54180af026200a40198171059651ac92880bf011a0c1c91c8157097e0de446c8a212d4e03ac6514033802600544978032817b57fc4b08029026a008403f80bc8193115c103879681830b5463640bd925e02f47e6400f8182003c18981b104ba03241a6888710aa5aec70380fb1c3e105442240fb801e0592064c00f065e0cb41958e21187e34a43fd934f1089030600781b11bb60a7c3a989d7065e30fc0608e20801f04f400780fb03ea0cbc09781d70ff20324157826300364d3c14b40c9801e03ec0fa812f03ae04f414b87f9027a1054064934f003504be197813d05c20b542b8818103d6076c19183410a720794b208007038e001415740fb801e03ec0eb80e905d20b540e3853903d503ee0bd80e985c20602007c0fb2b66003a047c32306920aeca35853503d2035c270800c809b0a24047400f809a03ec09e800f01aa03a4047c319011d03a609e800f01aa14dc07d40d586e20dfc039400f809a03ec18997cd001d016e1b38498801f0d243fd946b24a218b40a6800f01aa414404980e90e91003e15d946b24a218b40a685350d8a0d243fd825d062615e417091770d2a003c66381e902a60c8c55b8a3904f2035c13684e104d1003ea3592510c5a0d243fd83132d76039c42a967f110e003c1a6805b01d309dc0a9404d86265f3409e812f1cbe0b8467382d5009a14e46a8409581d20252039c01500123e14117828500e504bead980fa82470024091807281f70c4cbe680fb1bfe1d4c32989d70656397c63182e11aa207940018ce681f70974104812f1bfa15e41708cad02d2028c07d8c33065a1b0c8c682910a8103ee1708cad044203ea0b4c3232d26246c1278695016e01f46198a1d174d04be10487fb0ca6275c28f812f18c20b8403e815d269e2d72089d5f102d21142047c113011d050e284807f0986050c039402d87be00b2053c029253a05e4171840500a1022601480892696) (q (ReplayFast.packedGroup 6 0x7945018a370086080a00cc13d0002003c0088d6f001a35eca4a8c8b00321054039801d1b39006609e8001001e00446b7800d00120da46c396f306a2125c6ce4011827a00340048001001e35ec0c485770ca636741048d9f0022006442988ab2f1609c44788c8a80331b243fb83fd0b1e45cc493887f236213340334011801e04f400081891af6194c6ce82091b3e1fdc2bb800d00120da46c3863b2df5003609e8001001e35ec0c4801106d2361c0068d6f0d765bec6ce885911620264138400d80da0032008c00d06ba04f4000800f002228641b98d9d06c201ec0028b84802311d41ac800d06ba04f4000800f1af606246b789ff07fa194c6ce835b051a367c364870b183e0d141ac84750ff2014419381af04ca1af421280f72001003609e8001001e35ec006801108ea06b406a80178492022a008c00f000204f44ff80131ade01fc6c3852104520152006c001027a003c03f8d7b0022005c1b4800d1f8e41440859330802f00ac09e80a501aa14ca008c02b027a00040078d7b03120a24026800d1b3e03f40868cf92efa251c4288095000204f4007807f06d21484093400f800204f4014800f004600ac03f8019002200b4006810d002e35d4073838f20aa074c25e402d80520aa46ba802f00ed006601b8d67002621ec08a8d7c8023008c09e80090a1200ac01480bd1afe00b4008805d1af9004609e80090046142405e8d7f005a00dc0148019098200145bd85390022320460a977b128a5b4a016cd7501ce11acb97802d19de35f40c980332cfd008e09e8023001200c405e827b1afe35f418d801d1aea5cbcbdd801f19de00ce3b08c80806304f40118009006e359c43d8d7d08ae00c432e8092806300dc6b3887b1afa115c64080e500524154281865d1ae9008e01b806d1ace21ec6be845708ca320420e817f16f600cc253400f8002003c011806d004600a40158031014a10144798a13052a0222018c023057600a4018800d0266042c044806f045a064405384bf03ce00fc02f80b3263e19844d18286807f00a43058183218d00c601180290a6d00be0e991cf005e182c942847d058900be0f6920b066d008e4b08029027a008c0098115005e00c41c1815f007e074c8e7920b011500fe03f83b7208e0e942a4402f80260aa2011c023022a2584014813d036644bc0189051103200bc7fc90f909ae1284365403181ce0c240de8d690d9623346c4402f805e00a430587b7127500be014802f07de066433b8d40805f182c0258038804704f40118a17005e14a41ee80ea805f11940c38745005e0374b3f8453191900be01481a907be431a011c029027a00c40498023021a0804017811a806304f4018800708ae22e401f807d008a093c05481ba808b36246b880e703e100fe0ec8b790ca62e1a018c307005204f433b803300460df427587ab0ee6063c140803101a204840178087007100c602790c7020a139c013840900a1008e4b0841d0126008c01840338cee03ca011c12b00461704bdd81bc806331fc641818118ce323c2d28442804700a482a831702565e2c1fe80a90aee02e442c86951162105c0d7836702b236240698032801f008c32e8023001e04f4004858f0052000401f8073008a35c426b83fd0aee00c464680e52f1605fc42c8b870cee25c405b82cf1842057403540319ae215dc26b800900521dd4147806b00ae00c408140578fee520c4a288ad1056105c23480c2808b04f40148001001e008c01f8073090210341b980bd063236840c586c9008a32343ba81c500e211dc2ea913b21ee1d6c2f9883506d5011605e8da106320dcc01480e5059e33ec1a084c1000a2e1c33b8233118a08c40508197010e47a40a288eb058100fe09e803f003a01ca01fc6530af21fd409e80090b1e01cc02296f32f12037463f80690eea0a3c234845506aa01ac1bc8b79020200fc4a28947129245d4415883d109655dc0b680b7088a304c26c88d90f36053a01fc775007d0116329885310ba45cc49f91890e8a00fc63f80e5026d00fe004828f042e00c60b881948047003c09e80090b1e0004011803110020c6c3298d692f76574400f8c7f10a61d148b988c9051e01ac10b8101130d00c601881b91b1100c601480e70ae6140c0168d7109ae110c42985431d12206475d402d80520182011c00f027a00040118009005201cc05e831904f636846c486c92e5e039c2818cfb208e44a4049843302d5008e206800f027a0024014800100465bcc06e841d00e602f4ae88319061228b4191802d19e214e41338005021d00b618c82830af20c6c2068029027a5df43cd84a5128a1d148ba83552aee001c087869b0d2e46d4002863f0e5a092a011c85d127e46243a2800f2aee1a5c34d869510ae230c42991731002103409e80090b1e00a40008073017a0c640108161145a045c40f8817293233c43cc8795182e0a3c0bb824b05ca174a010c5790fea039c01184da801f04f4004858f00520004039800f037a008414c816280470fec02d80568043140c2b9844310a63d342a1400f800204f4014829902c60ff4005865d02b1002e2bb80a90fea5bd4429885910ba21fc458893f08d2105c8c483670e8a066a000c00f0046000401080bd081a00c4014813d001600fc02282e103020ba416a802d04260d0445c8122808b04f4018800b005200641a08a170245) (ReplayFast.packedGroup 6 0x4cf48a580250f2604cc92b80ff095e000c09c400d801e005400283dd07ce006c1b088e9035e1ab408f89c6800b0054002800d0002001c004801b002e06e40a38013191e0004007801b064a005400380090a1e1fe4011807d17120464014802700571f0c1a99140805305ac1398997204204c483a4027816a0a4a009c001000e00240a3801b00161644b978013190233bc00181df004203f414580b1055a1d3460a402180021e3c2c89199079e20f4177950a80270004287833b0232008a002c01b000a5f4c01080be800b001c00a801b058604c429a83712f921fe4161833901262a0400284ac800f000400580070a1a00b4000800f0016001c041802903a6007452c809100364eac0e7802701ce004c193895314ae0902014c001000e01fc2868022804f003c00080070016020c00d82eb0371001e00e802906ba006c3fc800b005e001c013802b010a021c01986d9006e132c27a804904d20c9c15882b5001e056c38a40378002003c1ae87f905860e6c1e983cd03c606a489980c72262138c3818705054202ec89b403386ba05f41e98038805700ac013c007005e00a400d8131004e07745288031841606ba013c001020a04340858133000e00bc014835d00361fe4161800b010e009c018825d0066026c028847509ce02740dc4033801e0ac48d089ca806300043fc82c321ae139c028809b013e1fe419391a10101001e00780df000e00a41ae8032805f00a41ae802f000e00c4019c02b0db203b46a04031801e037a017c35d0036198c017810b021a00c400782c3064e08240d7849510925ea4151823a806306ac00d402f801e198c014835d003a006c01583eb07b207240e781e301c60a2c1a082bf198616f2015c35d024100a61ae801b005600bc10a802903a20482017c02f00560d7400d817d07a62624024957f009d00be00d83ab06ba00ac00d811b06ba0b0c065839b047100ae000801d0036002c086820905ba03fa010c205035d0076ad9801b80020bac000800f0016007400a801b1b4200840188d71005e0dc46be81c3026604c436483fd03ca00ac0868cfb06661e441118075059e0e2c5c38c8d081e47cc1919641236d008600d8015003a002c010802f006301b418c8001001e3684004878f1afa1b24019402f803a3624073801b1b42002c26b8d71025205fc4298b8722e635f40e1815d2efa33ea010cda1001a35f46b881c30d92164c1fe80ab0162276c17786e08037005400e801b1afa0084115847506b20d74928946b00da08fc4f0803124720894bd0937080430084000800b003a362407385190ae6005400d835d04aa001c610802f09ae35c40ae812919f6216416888b1191a53d4191815b16d900be18c80c50126411a010c001003a005400d8d890a32039c0f4835d06921fec010831921ba411c04b809304d6116c19196412262094c0ce40218002002c0738519002a006c1ae801d09ae35c4094817f10b22e1c42597090042308200dc001003a0d24928946b0c5a07a4066800f03c10056000800b0a1a01fc007802d002a008c0d1801b26ee042c08693ab263e28bc4e5401d8002003c005887b12d600746b4802f0a1a01fc0168083003500be000800f001621ec00e802f0692468c63f832312d635a401881e901ad00c61b88475042208ac3fd834906460d64083925128d6514c11f87db044900be000800b12d621ec00e8d6906e235cc6b386c90b2600ac2178945290246c414e8cec8057000400780090a1e1e3c14d401d8002003c00591a312d600ac00e8319190600bc00480311b161e3c0b08033a27a08f48a04031801e023a017c06d0057003c000800b234625ac286802d03460aac10d802b0106320cb0a85391b1605848ab8cf08057000403f850d0037003c12c862b0436068c00a8023125e01949d581cf06820b0498f85bc8017000417580010036002c0de896b02b1006e00080170412083400581bd0ae60bb40ec801b128e215c09494950146060411080372932067a00dc001001e005c00581bd05da0764104820d0ae6230c41e802b005e002400d815b064e0d0413b810d2d860494b478184805f17342a581be8057003c14b401785d60002005c00105d60004005850d00fe005c0398036802f003c0158359035a0dfc23a8051002e05cc20f8fbe802f003c1bf8475002d002e1b8800d02c600dc2bb80a907fa002c017885310b2249c45884b106ce06a41fb80dd0e8a00c40df82cf030223a4b3f815880630434b8b8275131202c4106838b0b26112a005c00f001a0dc414b80370012163c0b183fd11d2002c0ac402fadea5e2cb7d815902ce0602016c0010a0e03e48a14029801e0a940fe4023897a3f1a010c25f21b900667fe801185123fe2007c7cb000100361b88052800b04fc0284001827a00040078d7b001a00446b7801910a645cc01180211b0e03540028072804304f4000800f1af600340088d6f0046006442b88c310a6002407383510e8a469c6ce86410d2a0082011c31900e5006609e8001001e00446b7801906d25bccad98d9c803300648b9813d0002003c0088d6f001a35ec06a8073063200161b9801d1b3a078c1b08a8b000a008c5c24019827a000400780111ade00346bd88bf0032151c2bc85731b3a361c06a807306320dcc0f183611b3e00143858b85183e008e1a2837306321fe4360841504be))) (q (ReplayFast.packedGroup 4 0x25d2002c00105d600440028015000e002400d800d234e00943a2801f037100360008011001a0054003800900361fe401180a9004e608a011c0010036004400a80070012143c01495b10046006442c807d116200b40178481064e11040188695214609fc20c402f8002001c004850f003606e440c80e720a900b600d8327002a001c00483710372007c015c745092900a60008011001a0054003800900361fe46b98027804e0dc40dc81472d4a5cbc63f885319da4d3c8b990071825009e000800f000e00240068d730f1e143c0058d670d920a6a012c31900b1004600d95b30021004e007802a8023000418983170622001c004850f00361fe4161802300fa004463f8b7902b60b74676834104ee146c092813f020d0046000800f000e0024287802300fa0c4c18b800d000a005400d80a900322664be2801106e2004c8a587c323de0d04046826101b6011c4ba82b70069004e000800f00121e3c1a98c8f01ea2e22008c001000e002428780a9003215dc189831105e60034002801b004a06e400884430f1e004a012c999046e47bc107808c8023000400380090a1e006c00888190372039c82f401180223fea009c8530a8635fa006c2090035001600d8209000a0034000800f021200541f38319000e0024287801b0ff20b0c0058327092a) (q (ReplayFast.packedGroup 3 0x2400d80050372051c3fc800b18fe08246b9859100425cbc07e8ced0516000c9a780b103be304c088917e800b000400d8327000a005400380090a1e0dc40068209002e003c1f583e506c2006400989992f8a330cabc803b2dba1cec158809b0cc6073c0e881f30639003e000801b002a0dc40068481000a001c004850f0016000416185351ffa450c1ef80310c920554226400d800202a400d80170412608c5238001001e001c004878f0036082400b801506e200142878011007a03bc00687c32b4a2a4467640118002006c3bd8017002a0dc400280070012143c244845508d211e4020814919da00361a0827700c6) (ReplayFast.packedGroup 1 0x13d003a005c002801b064e001c00481b90002110c42b88c300560d42000c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40288 : (runProg 6 (evenMask 217) (s40288,get4 s40288 0) p40288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h64 h72 h76 h78 h79 h80 h86 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u22 := (R u86 Z1095 86)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R (R Z7033 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u86 Z1135 86),Z4492,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u45 Z1885 45),(R Z5524 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2553 113),Z5816,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3596,(R (R Z7387 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1304,Z4587,Z1304,Z1304⟩,⟨Z2136,(R Z5600 u103 103),Z2136,Z2136⟩,⟨Z2679,Z6036,Z2679,Z2679⟩⟩,⟨⟨(R u12 Z522 12),Z3800,(R (R Z7758 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),Z4700,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2245,(R Z5664 u103 103),Z2245,Z2245⟩,⟨Z2844,Z6468,Z2844,Z2844⟩⟩,⟨⟨Z967,Z4310,Z967,Z967⟩,⟨Z1759,Z5368,Z1759,Z1759⟩,⟨(R u109 Z2360 109),Z5732,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2994,Z6757,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3258 u128 128),(R Z7148 u40 40),(R u65 Z30 65)⟩,⟨Z1158,Z4518,Z1158,Z1158⟩,⟨Z1956,Z5540,Z1956,Z1956⟩,⟨(R u49 Z2590 49),(R Z5836 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3651,Z7547,(R Z244 u77 77)⟩,⟨(R Z1357 u92 92),Z4615,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2171,Z5616,Z2171,Z2171⟩,⟨(R Z2757 u22 22),Z6144,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u12 Z580 12),Z3848,(R (R Z7793 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u93 Z1530 93),Z4723,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2262 12),(R Z5680 u103 103),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2887 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u28 Z994 28),Z4411,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1812 u103 103),Z5384,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2435,Z5752,Z2435,Z2435⟩,⟨Z3028,Z6815,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R (R Z7256 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1195,Z4536,Z1195,Z1195⟩,⟨Z1975,(R Z5564 u103 103),Z1975,Z1975⟩,⟨Z2640,Z5854,Z2640,Z2640⟩⟩,⟨⟨(R u8 Z356 8),Z3708,(R (R Z7622 u64 64) u128 128),(R u8 Z356 8)⟩,⟨(R Z1408 u92 92),(R Z4646 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2188,Z5632,Z2188,Z2188⟩,⟨(R u86 Z2780 86),Z6216,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3880,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5335,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2294 u76 76),Z5698,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u113 Z2939 113),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z1018,(R Z4440 u103 103),Z1018,Z1018⟩,⟨(R Z1840 u40 40),Z5401,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2496 49),Z5776,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3047,(R Z6857 u40 40),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R (R Z7319 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u86 Z1229 86),(R Z4559 u103 103),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5584,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2663,Z5956,Z2663,Z2663⟩⟩,⟨⟨(R u14 Z465 14),Z3758,(R (R Z7681 u64 64) u128 128),(R u14 Z465 14)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z4675,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2225,Z5648,Z2225,Z2225⟩,⟨Z2810,(R (R Z6292 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z923,Z4275,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5351,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2325 109),Z5714,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2973,Z6696,Z2973,Z2973⟩⟩,⟨⟨(R u29 Z1057 29),Z4467,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1858,Z5417,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3080,(R Z6924 u40 40),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R (R Z7067 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u86 Z1139 86),Z4499,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u109 Z1917 109),Z5528,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),(R Z5821 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3617,(R (R Z7397 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u28 Z1323 28),(R Z4592 u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2151,Z5604,Z2151,Z2151⟩,⟨(R u113 Z2713 113),Z6075,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3814,(R (R Z7767 u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R u93 Z1493 93),Z4706,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2249 12),Z5668,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6484,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z979,Z4374,Z979,Z979⟩,⟨Z1763,Z5372,Z1763,Z1763⟩,⟨(R u45 Z2383 45),Z5736,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2998,(R Z6771 u40 40),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R (R Z7162 u64 64) u128 128),Z35⟩,⟨Z1171,(R Z4523 u103 103),Z1171,Z1171⟩,⟨Z1962,Z5548,Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z5840,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3656,(R (R Z7563 u64 64) u128 128),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u28 Z1362 28),(R Z4623 u103 103),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2176,Z5620,Z2176,Z2176⟩,⟨(R u86 Z2764 86),Z6160,(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3855,(R Z7799 u40 40),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,Z4728,Z1553,Z1553⟩,⟨Z2271,(R Z5684 u103 103),Z2271,Z2271⟩,⟨(R Z2891 u128 128),Z6584,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u28 Z998 28),Z4418,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1817 u103 103),Z5388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5758,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3032,(R (R Z6828 u64 64) u128 128),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R Z7266 u40 40),(R u65 Z69 65)⟩,⟨Z1199,Z4540,Z1199,Z1199⟩,⟨(R Z1998 u40 40),Z5570,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2646,Z5858,Z2646,Z2646⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3716,(R (R Z7651 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1412,Z4652,Z1412,Z1412⟩,⟨Z2198,Z5636,Z2198,Z2198⟩,⟨Z2795,(R (R Z6232 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3884,(R (R Z7831 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5339,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2303 45),Z5702,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2950,Z6644,Z2950,Z2950⟩⟩,⟨⟨Z1025,Z4446,Z1025,Z1025⟩,⟨Z1846,Z5405,Z1846,Z1846⟩,⟨(R u113 Z2508 113),Z5781,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3051,Z6863,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R Z7354 u40 40),(R u65 Z118 65)⟩,⟨Z1236,Z4564,Z1236,Z1236⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨Z2667,Z5980,Z2667,Z2667⟩⟩,⟨⟨(R u12 Z475 12),Z3762,Z7734,(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z4680,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2232,Z5652,Z2232,Z2232⟩,⟨Z2820,Z6416,Z2820,Z2820⟩⟩,⟨⟨(R u86 Z927 86),Z4288,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1723,Z5356,Z1723,Z1723⟩,⟨(R u45 Z2331 45),Z5718,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2979,(R (R Z6712 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z4472,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1862,Z5512,Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z5801,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6974 u40 40),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u128 128),Z7109,(R u65 Z22 65)⟩,⟨(R u86 Z1143 86),Z4504,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1941,Z5532,Z1941,Z1941⟩,⟨(R u49 Z2576 49),(R Z5825 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3632,Z7506,(R (R Z192 u72 72) u76 76)⟩,⟨Z1342,Z4599,Z1342,Z1342⟩,⟨Z2157,Z5608,Z2157,Z2157⟩,⟨(R u113 Z2726 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3826,(R Z7774 u40 40),(R Z562 u76 76)⟩,⟨Z1500,Z4711,Z1500,Z1500⟩,⟨Z2253,(R Z5672 u103 103),Z2253,Z2253⟩,⟨Z2870,(R Z6540 u40 40),Z2870,Z2870⟩⟩,⟨⟨Z985,Z4387,Z985,Z985⟩,⟨Z1783,Z5376,Z1783,Z1783⟩,⟨(R u45 Z2394 45),Z5741,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3006,Z6799,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z7181,(R u1 Z41 1)⟩,⟨Z1180,Z4527,Z1180,Z1180⟩,⟨Z1966,Z5555,Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z5845,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3675,Z7573,Z300⟩,⟨Z1380,(R Z4631 u103 103),Z1380,Z1380⟩,⟨Z2180,Z5624,Z2180,Z2180⟩,⟨Z2772,Z6184,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3868,(R Z7805 u40 40),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1564 29),Z5327,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,Z5689,Z2279,Z2279⟩,⟨(R u49 Z2901 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u28 Z1003 28),Z4428,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1822,(R Z5392 u103 103),Z1822,Z1822⟩,⟨(R u80 Z2470 80),(R Z5764 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3037,Z6842,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,(R (R (R Z7271 u40 40) u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u8 Z1209 8),Z4546,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2002 u40 40),Z5574,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2651,Z5862,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3726,(R Z7660 u40 40),(R u65 Z434 65)⟩,⟨(R u28 Z1417 28),Z4660,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2209,Z5640,Z2209,Z2209⟩,⟨Z2802,Z6260,Z2802,Z2802⟩⟩,⟨⟨Z883,Z3958,(R (R Z7847 u64 64) u128 128),Z883⟩,⟨(R u80 Z1646 80),Z5343,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2314 109),Z5706,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2959,Z6656,Z2959,Z2959⟩⟩,⟨⟨Z1034,Z4454,Z1034,Z1034⟩,⟨Z1850,Z5409,Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z5785,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u28 Z3056 28),(R (R Z6877 u64 64) u128 128),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7370 u40 40),(R u65 Z128 65)⟩,⟨Z1245,Z4573,Z1245,Z1245⟩,⟨(R u45 Z2096 45),Z5592,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2671,(R Z6000 u40 40),Z2671,Z2671⟩⟩,⟨⟨Z505,Z3767,(R Z7741 u40 40),Z505⟩,⟨(R u29 Z1470 29),Z4687,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,Z5656,Z2237,Z2237⟩,⟨(R Z2834 u103 103),Z6432,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z941,Z4296,Z941,Z941⟩,⟨Z1737,Z5360,Z1737,Z1737⟩,⟨(R u45 Z2335 45),Z5723,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2986,Z6724,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z1124 86),Z4479,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1866,Z5516,Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z5805,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7001 u40 40),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3233 u64 64),(R (R Z7136 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u86 Z1147 86),Z4511,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R Z1947 u40 40),Z5536,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2586 49),(R Z5832 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7534,(R u65 Z221 65)⟩,⟨Z1353,Z4607,Z1353,Z1353⟩,⟨Z2164,Z5612,Z2164,Z2164⟩,⟨Z2742,Z6124,Z2742,Z2742⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3832,(R (R Z7781 u64 64) u128 128),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1507 29),Z4716,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2258 12),Z5676,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2878,Z6556,Z2878,Z2878⟩⟩,⟨⟨Z990,Z4396,Z990,Z990⟩,⟨Z1791,Z5380,Z1791,Z1791⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5748,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3016,Z6808,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R Z7230 u40 40),(R u1 Z45 1)⟩,⟨Z1190,Z4531,Z1190,Z1190⟩,⟨Z1971,(R Z5559 u103 103),Z1971,Z1971⟩,⟨Z2626,Z5850,Z2626,Z2626⟩⟩,⟨⟨(R u79 Z340 79),Z3684,(R (R Z7604 u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1403,(R Z4639 u103 103),Z1403,Z1403⟩,⟨Z2184,(R Z5628 u103 103),Z2184,Z2184⟩,⟨(R u86 Z2776 86),(R Z6204 u40 40),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3876,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1581 93),Z5331,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2290 u76 76),Z5694,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u113 Z2927 113),(R Z6612 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u28 Z1007 28),Z4435,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1832,Z5397,Z1832,Z1832⟩,⟨(R u80 Z2479 80),Z5769,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R (R Z7286 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1219,Z4551,Z1219,Z1219⟩,⟨Z2070,Z5579,Z2070,Z2070⟩,⟨Z2659,Z5869,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z447 65),Z3738,Z7668,(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z4667,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2215,Z5644,Z2215,Z2215⟩,⟨Z2806,Z6276,Z2806,Z2806⟩⟩,⟨⟨(R Z908 u22 22),Z4266,(R (R Z7852 u64 64) u128 128),(R Z908 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5347,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),Z5710,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2965,Z6676,Z2965,Z2965⟩⟩,⟨⟨(R Z1039 u92 92),Z4459,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1854,Z5413,Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R Z5790 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3066,(R (R Z6900 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3543,(R Z7375 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1286 93),Z4579,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5596,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2675,Z6016,Z2675,Z2675⟩⟩,⟨⟨(R Z509 u76 76),Z3774,(R (R (R Z7747 u40 40) u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4694,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨(R Z2838 u103 103),(R (R Z6448 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z958,Z4304,Z958,Z958⟩,⟨Z1752,Z5364,Z1752,Z1752⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5728 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩,⟨⟨(R u86 Z1131 86),Z4487,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1870,Z5520,Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z5812,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3181 u64 64),(R (R Z7035 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u86 Z1136 86),Z4495,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u45 Z1886 45),Z5525,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2554 113),(R Z5817 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3613,(R (R Z7391 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨Z2144,Z5601,Z2144,Z2144⟩,⟨Z2680,Z6039,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z550 79),Z3810,Z7760,(R u79 Z550 79)⟩,⟨(R u93 Z1489 93),Z4702,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2246 12),Z5665,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2847,Z6472,Z2847,Z2847⟩⟩,⟨⟨Z969,Z4311,Z969,Z969⟩,⟨Z1760,Z5369,Z1760,Z1760⟩,⟨(R u109 Z2361 109),Z5733,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2995,(R (R Z6763 u64 64) u128 128),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1161,Z4519,Z1161,Z1161⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u49 Z2591 49),(R Z5837 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3652,(R (R Z7551 u64 64) u128 128),Z247⟩,⟨Z1358,Z4616,Z1358,Z1358⟩,⟨Z2172,(R Z5617 u103 103),Z2172,Z2172⟩,⟨(R Z2759 u22 22),Z6148,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z3849,(R (R Z7795 u64 64) u128 128),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z4724,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨Z2263,(R Z5681 u103 103),Z2263,Z2263⟩,⟨(R Z2888 u128 128),(R Z6572 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z995,Z4412,Z995,Z995⟩,⟨(R Z1813 u103 103),Z5385,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5753 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3029,(R (R Z6817 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7257 u40 40),(R u65 Z66 65)⟩,⟨Z1196,Z4537,Z1196,Z1196⟩,⟨Z1976,Z5566,Z1976,Z1976⟩,⟨Z2642,Z5855,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z359 8),Z3710,(R (R Z7626 u64 64) u128 128),(R u8 Z359 8)⟩,⟨(R Z1409 u92 92),(R Z4647 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2189,Z5633,Z2189,Z2189⟩,⟨Z2781,Z6220,Z2781,Z2781⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3881,(R (R Z7822 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5336,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2297 45),Z5699,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2942,Z6632,Z2942,Z2942⟩⟩,⟨⟨Z1019,Z4441,Z1019,Z1019⟩,⟨(R Z1843 u40 40),Z5402,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2505 49),Z5777,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3048,(R Z6858 u40 40),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,Z7323,(R u65 Z115 65)⟩,⟨(R u86 Z1231 86),(R Z4560 u103 103),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5585,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2664,Z5960,Z2664,Z2664⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3759,(R (R Z7684 u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u28 Z1426 28),Z4676,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2229,Z5649,Z2229,Z2229⟩,⟨Z2815,(R (R Z6400 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z924,Z4276,Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5715,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2975,(R (R Z6700 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z1065 u22 22),Z4468,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1859,Z5509,Z1859,Z1859⟩,⟨Z2522,Z5798,Z2522,Z2522⟩,⟨Z3081,(R (R Z6931 u64 64) u128 128),Z3081,Z3081⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u128 128),(R (R Z7094 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u86 Z1140 86),Z4500,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z1920 u103 103),Z5529,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5822 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3618,Z7489,(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,Z4594,Z1327,Z1327⟩,⟨Z2152,Z5605,Z2152,Z2152⟩,⟨(R u113 Z2714 113),Z6076,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3817,(R (R Z7768 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u93 Z1495 93),Z4707,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2250,Z5669,Z2250,Z2250⟩,⟨(R (R Z2866 u40 40) u64 64),Z6488,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z980,Z4376,Z980,Z980⟩,⟨Z1765,Z5373,Z1765,Z1765⟩,⟨(R u45 Z2384 45),Z5737,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z2999,Z6772,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7169 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1172,(R Z4524 u103 103),Z1172,Z1172⟩,⟨Z1963,Z5549,Z1963,Z1963⟩,⟨(R u113 Z2605 113),Z5841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3671,(R (R Z7565 u64 64) u128 128),(R u86 Z283 86)⟩,⟨(R u28 Z1368 28),(R Z4624 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2177,Z5621,Z2177,Z2177⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3857,(R Z7800 u40 40),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z4730,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2273,(R Z5685 u103 103),Z2273,Z2273⟩,⟨(R Z2892 u128 128),Z6588,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z999,Z4420,Z999,Z999⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5759,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3033,Z6839,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7268 u40 40),(R u65 Z70 65)⟩,⟨Z1200,Z4542,Z1200,Z1200⟩,⟨(R Z1999 u40 40),Z5571,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2647,Z5859,Z2647,Z2647⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3719,(R Z7652 u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u28 Z1414 28),Z4655,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2199,Z5637,Z2199,Z2199⟩,⟨Z2796,Z6244,Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3885,(R (R Z7832 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5340,Z1606,Z1606⟩,⟨(R u45 Z2306 45),Z5703,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2952,Z6648,Z2952,Z2952⟩⟩,⟨⟨Z1027,Z4450,Z1027,Z1027⟩,⟨Z1847,Z5406,Z1847,Z1847⟩,⟨(R u113 Z2509 113),Z5782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3052,Z6866,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R (R Z7361 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u86 Z1238 86),Z4566,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u45 Z2084 45),Z5589,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2668,Z5984,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z476 14),Z3763,Z7735,(R u14 Z476 14)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z4681,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2234,Z5653,Z2234,Z2234⟩,⟨Z2822,(R Z6420 u40 40),Z2822,Z2822⟩⟩,⟨⟨(R u86 Z928 86),Z4293,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1733,Z5357,Z1733,Z1733⟩,⟨(R u45 Z2332 45),Z5719,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,Z6714,Z2983,Z2983⟩⟩,⟨⟨(R u93 Z1082 93),Z4474,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R Z5513 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z5802,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R Z7110 u40 40),(R u65 Z23 65)⟩,⟨(R u86 Z1144 86),Z4506,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨(R u49 Z2577 49),(R Z5826 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3633,(R (R Z7511 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨Z1343,Z4600,Z1343,Z1343⟩,⟨Z2158,(R Z5609 u103 103),Z2158,Z2158⟩,⟨Z2731,Z6104,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z567 12),Z3827,(R (R (R Z7775 u40 40) u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4712,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2254,Z5673,Z2254,Z2254⟩,⟨Z2872,Z6544,Z2872,Z2872⟩⟩,⟨⟨Z986,Z4388,Z986,Z986⟩,⟨Z1784,Z5377,Z1784,Z1784⟩,⟨(R u45 Z2396 45),Z5742,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3009,Z6803,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R (R Z7187 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1181,Z4528,Z1181,Z1181⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨(R u113 Z2615 113),Z5847,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3679,(R (R Z7577 u64 64) u128 128),(R u8 Z304 8)⟩,⟨Z1400,(R Z4632 u103 103),Z1400,Z1400⟩,⟨Z2181,(R Z5625 u103 103),Z2181,Z2181⟩,⟨(R u86 Z2773 86),Z6188,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3873,(R Z7806 u40 40),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1566 29),Z5328,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2280,Z5691,Z2280,Z2280⟩,⟨(R u49 Z2902 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u28 Z1004 28),Z4430,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1826,(R Z5394 u103 103),Z1826,Z1826⟩,⟨Z2472,(R Z5765 u103 103),Z2472,Z2472⟩,⟨Z3038,(R (R Z6847 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7275,(R u1 Z91 1)⟩,⟨Z1210,Z4547,Z1210,Z1210⟩,⟨Z2003,Z5575,Z2003,Z2003⟩,⟨Z2652,Z5864,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R Z7661 u40 40),(R u65 Z440 65)⟩,⟨(R u28 Z1418 28),Z4662,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2210,Z5641,Z2210,Z2210⟩,⟨Z2803,(R Z6264 u40 40),Z2803,Z2803⟩⟩,⟨⟨(R Z905 u22 22),Z4258,(R (R Z7848 u64 64) u128 128),(R Z905 u22 22)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5344 u103 103),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u109 Z2315 109),Z5707,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2961,Z6660,Z2961,Z2961⟩⟩,⟨⟨(R Z1036 u92 92),Z4455,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1851,Z5410,Z1851,Z1851⟩,⟨(R u113 Z2513 113),Z5786,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3060,(R (R Z6880 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R Z7371 u40 40),(R u65 Z129 65)⟩,⟨(R Z1252 u72 72),Z4575,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2107,Z5593,Z2107,Z2107⟩,⟨Z2672,Z6004,Z2672,Z2672⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3769,(R Z7742 u40 40),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1472 29),Z4688,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,Z5657,Z2238,Z2238⟩,⟨Z2835,Z6436,Z2835,Z2835⟩⟩,⟨⟨Z953,Z4297,Z953,Z953⟩,⟨Z1749,Z5361,Z1749,Z1749⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5724,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2987,(R (R Z6730 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u86 Z1125 86),Z4480,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1867,Z5517,Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3105,(R (R Z7008 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),(R Z7137 u40 40),(R u65 Z27 65)⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨(R Z1948 u40 40),Z5537,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2587 49),(R Z5833 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7536,(R u65 Z227 65)⟩,⟨(R Z1354 u92 92),Z4608,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2165,Z5613,Z2165,Z2165⟩,⟨Z2745,Z6132,Z2745,Z2745⟩⟩,⟨⟨(R u12 Z574 12),Z3842,(R (R Z7786 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4719,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2259,Z5677,Z2259,Z2259⟩,⟨Z2879,Z6560,Z2879,Z2879⟩⟩,⟨⟨(R u28 Z991 28),Z4404,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1799,Z5381,Z1799,Z1799⟩,⟨(R u109 Z2420 109),Z5749,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,(R (R Z7237 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1191,Z4532,Z1191,Z1191⟩,⟨Z1972,(R Z5560 u103 103),Z1972,Z1972⟩,⟨Z2628,Z5851,Z2628,Z2628⟩⟩,⟨⟨(R u79 Z343 79),Z3688,(R Z7606 u40 40),(R u79 Z343 79)⟩,⟨Z1404,(R Z4640 u103 103),Z1404,Z1404⟩,⟨Z2185,(R Z5629 u103 103),Z2185,Z2185⟩,⟨Z2777,Z6207,Z2777,Z2777⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3877,(R Z7812 u40 40),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5332 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2291 u76 76),Z5695,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u113 Z2928 113),(R Z6616 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1008,Z4436,Z1008,Z1008⟩,⟨Z1833,Z5398,Z1833,Z1833⟩,⟨(R Z2482 u128 128),Z5770,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3044,Z6853,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R (R Z7289 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u8 Z1220 8),Z4552,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2073,Z5581,Z2073,Z2073⟩,⟨Z2660,Z5870,Z2660,Z2660⟩⟩,⟨⟨(R Z455 u77 77),Z3739,Z7671,(R Z455 u77 77)⟩,⟨(R u28 Z1422 28),Z4668,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2218,Z5645,Z2218,Z2218⟩,⟨Z2807,Z6280,Z2807,Z2807⟩⟩,⟨⟨(R u86 Z920 86),Z4270,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5348,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2320 109),Z5711,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2969,Z6680,Z2969,Z2969⟩⟩,⟨⟨(R Z1040 u92 92),Z4462,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1855,Z5414,Z1855,Z1855⟩,⟨(R u113 Z2517 113),(R Z5793 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u28 Z3067 28),(R Z6909 u40 40),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3566,(R (R (R Z7376 u40 40) u64 64) u128 128),(R u8 Z154 8)⟩,⟨(R u93 Z1287 93),Z4580,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5597,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2676,Z6020,Z2676,Z2676⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3793,Z7748,(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),Z4696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨(R Z2839 u103 103),Z6456,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z959,Z4306,Z959,Z959⟩,⟨Z1753,(R Z5365 u103 103),Z1753,Z1753⟩,⟨(R u109 Z2356 109),(R Z5729 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2991,(R (R Z6747 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u86 Z1132 86),Z4488,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z5813,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7020,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3182 u64 64),(R Z7045 u40 40),(R u1 Z6 1)⟩,⟨(R u86 Z1137 86),Z4496,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u109 Z1905 109),Z5526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),(R Z5819 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z177,Z3614,(R (R Z7394 u64 64) u128 128),Z177⟩,⟨(R u28 Z1321 28),(R Z4589 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2145,Z5602,Z2145,Z2145⟩,⟨(R u49 Z2682 49),Z6040,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3811,(R (R Z7762 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1490 93),Z4703,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z2853,Z6476,Z2853,Z2853⟩⟩,⟨⟨Z971,Z4312,Z971,Z971⟩,⟨Z1761,Z5370,Z1761,Z1761⟩,⟨(R u109 Z2363 109),Z5734,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2996,Z6766,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),Z7154,(R u65 Z32 65)⟩,⟨Z1166,Z4520,Z1166,Z1166⟩,⟨Z1960,(R Z5543 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2602 113),Z5838,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3653,(R (R Z7556 u64 64) u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨(R Z1359 u92 92),Z4619,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2174,Z5618,Z2174,Z2174⟩,⟨Z2762,Z6152,Z2762,Z2762⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3850,(R (R Z7796 u64 64) u128 128),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1533 93),Z4726,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2269,(R Z5682 u103 103),Z2269,Z2269⟩,⟨Z2889,Z6576,Z2889,Z2889⟩⟩,⟨⟨Z996,Z4414,Z996,Z996⟩,⟨(R Z1814 u103 103),Z5386,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5754,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3030,(R Z6821 u40 40),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3370,(R (R Z7264 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1197,Z4538,Z1197,Z1197⟩,⟨Z1990,Z5568,Z1990,Z1990⟩,⟨Z2644,Z5856,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z365 8),Z3712,(R (R Z7629 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R Z1410 u92 92),(R Z4648 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2191,Z5634,Z2191,Z2191⟩,⟨Z2787,Z6224,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3882,(R (R Z7826 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5337,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2298 45),Z5700,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2946,Z6636,Z2946,Z2946⟩⟩,⟨⟨Z1021,Z4442,Z1021,Z1021⟩,⟨(R Z1844 u40 40),Z5403,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2506 113),Z5778,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3049,(R Z6859 u40 40),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R (R Z7331 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1232,Z4562,Z1232,Z1232⟩,⟨(R (R Z2081 u72 72) u103 103),Z5586,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2665,Z5964,Z2665,Z2665⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3760,(R (R Z7686 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z4677,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2230,Z5650,Z2230,Z2230⟩,⟨Z2817,Z6404,Z2817,Z2817⟩⟩,⟨⟨Z925,Z4280,Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,Z5716,Z2329,Z2329⟩,⟨Z2976,Z6704,Z2976,Z2976⟩⟩,⟨⟨(R u93 (R u86 Z1070 86) 93),Z4470,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z5799,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3086,(R (R Z6958 u64 64) u128 128),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),(R (R Z7106 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u86 Z1141 86),Z4502,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨Z2574,(R Z5823 u103 103),Z2574,Z2574⟩⟩,⟨⟨(R Z190 u72 72),Z3619,Z7495,(R Z190 u72 72)⟩,⟨Z1332,Z4595,Z1332,Z1332⟩,⟨Z2154,Z5606,Z2154,Z2154⟩,⟨(R u113 Z2719 113),Z6080,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3818,(R Z7769 u40 40),(R u79 Z557 79)⟩,⟨(R u93 Z1497 93),Z4708,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),Z5670,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2867,(R (R Z6492 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z983,Z4378,Z983,Z983⟩,⟨Z1770,(R Z5374 u103 103),Z1770,Z1770⟩,⟨(R u45 Z2385 45),Z5739,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3000,(R (R Z6778 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R (R Z7171 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1173,Z4525,Z1173,Z1173⟩,⟨Z1964,Z5550,Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z5842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3672,(R Z7570 u40 40),(R u86 Z292 86)⟩,⟨(R u28 Z1369 28),(R Z4627 u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2178,Z5622,Z2178,Z2178⟩,⟨(R u86 Z2769 86),(R (R Z6168 u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3861,(R Z7801 u40 40),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z4731,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2274,(R Z5686 u103 103),Z2274,Z2274⟩,⟨Z2893,Z6592,Z2893,Z2893⟩⟩,⟨⟨(R u28 Z1000 28),Z4422,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1820,(R Z5390 u103 103),Z1820,Z1820⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5760,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3034,(R Z6840 u40 40),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R Z7269 u40 40),(R u65 Z71 65)⟩,⟨Z1201,Z4543,Z1201,Z1201⟩,⟨(R Z2000 u40 40),Z5572,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2649,Z5860,Z2649,Z2649⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3721,Z7655,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u28 Z1415 28),Z4656,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2203,Z5638,Z2203,Z2203⟩,⟨Z2797,Z6248,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3886,(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5341,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5704,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2953,(R (R Z6651 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z1028,Z4451,Z1028,Z1028⟩,⟨Z1848,Z5407,Z1848,Z1848⟩,⟨(R u113 Z2510 113),Z5783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3054,(R (R Z6868 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R Z7362 u40 40),(R u65 Z126 65)⟩,⟨(R u86 Z1240 86),Z4568,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u45 Z2089 45),(R Z5590 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2669,Z5992,Z2669,Z2669⟩⟩,⟨⟨(R u14 Z478 14),Z3764,Z7736,(R u14 Z478 14)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z4683,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2235,Z5654,Z2235,Z2235⟩,⟨Z2828,Z6424,Z2828,Z2828⟩⟩,⟨⟨Z933,Z4294,Z933,Z933⟩,⟨Z1735,Z5358,Z1735,Z1735⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5721,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2984,Z6722,Z2984,Z2984⟩⟩,⟨⟨(R u93 Z1083 93),Z4475,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5514,Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z5803,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3102 u92 92),(R Z6993 u40 40),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7111,(R u65 Z24 65)⟩,⟨(R u86 Z1145 86),Z4508,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R Z1945 u40 40),(R Z5534 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2578 49),(R Z5827 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,Z7526,(R u1 Z195 1)⟩,⟨Z1350,Z4602,Z1350,Z1350⟩,⟨Z2159,Z5610,Z2159,Z2159⟩,⟨Z2734,Z6108,Z2734,Z2734⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3829,Z7776,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1504 29),Z4713,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2255 12),Z5674,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2873,Z6548,Z2873,Z2873⟩⟩,⟨⟨Z988,(R Z4390 u103 103),Z988,Z988⟩,⟨Z1788,Z5378,Z1788,Z1788⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3011,(R (R Z6805 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R (R Z7214 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1184,Z4529,Z1184,Z1184⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨(R u113 Z2616 113),Z5848,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3680,(R (R Z7596 u64 64) u128 128),(R u8 Z307 8)⟩,⟨Z1401,(R Z4635 u103 103),Z1401,Z1401⟩,⟨Z2182,(R Z5626 u103 103),Z2182,Z2182⟩,⟨Z2774,Z6196,Z2774,Z2774⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3874,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1568 29),Z5329,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2282,Z5692,Z2282,Z2282⟩,⟨(R u49 Z2907 49),(R Z6604 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z1005,Z4433,Z1005,Z1005⟩,⟨Z1827,(R Z5395 u103 103),Z1827,Z1827⟩,⟨(R u80 Z2474 80),(R Z5766 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3041,(R Z6848 u40 40),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R (R Z7277 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u8 Z1211 8),Z4548,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2067,Z5576,Z2067,Z2067⟩,⟨Z2653,Z5866,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R (R (R Z7666 u40 40) u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z4663,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2211,Z5642,Z2211,Z2211⟩,⟨Z2804,Z6268,Z2804,Z2804⟩⟩,⟨⟨(R Z906 u22 22),Z4260,(R (R Z7850 u64 64) u128 128),(R Z906 u22 22)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R u109 Z2316 109),Z5708,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2962,Z6668,Z2962,Z2962⟩⟩,⟨⟨(R Z1037 u92 92),Z4456,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1852,Z5411,Z1852,Z1852⟩,⟨(R u113 Z2514 113),Z5787,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u28 Z3061 28),(R (R Z6882 u64 64) u128 128),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z7373 u40 40),(R u65 Z130 65)⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5594,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2673,Z6008,Z2673,Z2673⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3771,(R Z7743 u40 40),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1474 29),Z4691,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z5658,Z2239,Z2239⟩,⟨(R Z2836 u103 103),Z6440,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z954,Z4300,Z954,Z954⟩,⟨Z1750,Z5362,Z1750,Z1750⟩,⟨(R u45 Z2337 45),(R Z5725 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2988,Z6734,Z2988,Z2988⟩⟩,⟨⟨(R u86 Z1127 86),(R Z4483 u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1868,Z5518,Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z5807,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7009 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),(R (R Z7144 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1154,Z4514,Z1154,Z1154⟩,⟨(R Z1950 u40 40),Z5538,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2588 49),(R Z5834 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R (R Z7538 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R Z1355 u92 92),Z4611,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2166,Z5614,Z2166,Z2166⟩,⟨Z2748,Z6136,Z2748,Z2748⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z3843,Z7788,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1527 93),Z4720,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2260 12),Z5678,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2882,Z6564,Z2882,Z2882⟩⟩,⟨⟨Z992,Z4406,Z992,Z992⟩,⟨Z1800,(R Z5382 u103 103),Z1800,Z1800⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5750,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3023,(R Z6810 u40 40),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R Z7249 u40 40),(R u65 Z63 65)⟩,⟨Z1193,Z4534,Z1193,Z1193⟩,⟨Z1973,(R Z5562 u103 103),Z1973,Z1973⟩,⟨Z2633,Z5852,Z2633,Z2633⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3703,(R (R (R Z7611 u40 40) u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,(R Z4643 u103 103),Z1406,Z1406⟩,⟨Z2186,(R Z5630 u103 103),Z2186,Z2186⟩,⟨(R u86 Z2778 86),Z6208,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3878,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1583 93),Z5333,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2292 u76 76),Z5696,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u113 Z2933 113),(R Z6620 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4437 u103 103),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1834,Z5399,Z1834,Z1834⟩,⟨(R u49 Z2490 49),Z5771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,(R (R Z6855 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,(R (R Z7291 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u8 Z1221 8),Z4555,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2077 u103 103),Z5582,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2661,Z5871,Z2661,Z2661⟩⟩,⟨⟨Z459,Z3741,(R (R Z7672 u64 64) u128 128),Z459⟩,⟨(R u28 (R u12 Z1423 12) 28),Z4671,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2223,Z5646,Z2223,Z2223⟩,⟨Z2808,Z6284,Z2808,Z2808⟩⟩,⟨⟨(R u86 Z921 86),Z4272,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5349,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),Z5712,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2970,(R (R Z6688 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R Z1041 u92 92),Z4464,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,Z5415,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z5794 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u28 Z3068 28),Z6910,(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3589,Z7381,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1292 93),Z4583,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5598,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2677,Z6024,Z2677,Z2677⟩⟩,⟨⟨Z512,Z3794,Z7749,Z512⟩,⟨(R u93 Z1485 93),Z4697,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z5662,Z2243,Z2243⟩,⟨Z2840,Z6460,Z2840,Z2840⟩⟩,⟨⟨Z960,Z4308,Z960,Z960⟩,⟨Z1755,Z5366,Z1755,Z1755⟩,⟨(R u109 Z2357 109),(R Z5730 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2992,Z6748,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z1133 86),Z4490,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u45 Z1873 45),Z5522,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),Z5814,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3183,(R (R Z7052 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u86 Z1138 86),Z4498,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u109 Z1906 109),Z5527,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),(R Z5820 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z183,Z3615,(R (R Z7396 u64 64) u128 128),Z183⟩,⟨(R u28 Z1322 28),(R Z4591 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2150,Z5603,Z2150,Z2150⟩,⟨(R u113 Z2708 113),Z6068,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z554,Z3813,(R (R Z7765 u64 64) u128 128),Z554⟩,⟨(R u93 Z1492 93),Z4704,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2248,Z5667,Z2248,Z2248⟩,⟨(R (R Z2864 u40 40) u64 64),Z6480,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z972,Z4372,Z972,Z972⟩,⟨Z1762,Z5371,Z1762,Z1762⟩,⟨Z2382,Z5735,Z2382,Z2382⟩,⟨Z2997,Z6770,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),(R (R Z7157 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1167,(R Z4522 u103 103),Z1167,Z1167⟩,⟨Z1961,Z5547,Z1961,Z1961⟩,⟨(R u113 Z2603 113),Z5839,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3654,(R (R Z7560 u64 64) u128 128),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1360,Z4620,Z1360,Z1360⟩,⟨Z2175,Z5619,Z2175,Z2175⟩,⟨Z2763,Z6156,Z2763,Z2763⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3854,(R Z7797 u40 40),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 (R u86 Z1535 86) 93),Z4727,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨Z2270,(R Z5683 u103 103),Z2270,Z2270⟩,⟨(R Z2890 u128 128),Z6580,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u28 Z997 28),Z4416,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨(R (R Z2458 u16 16) u64 64),Z5756,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3031,Z6823,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z7265 u40 40),(R u65 Z68 65)⟩,⟨Z1198,Z4539,Z1198,Z1198⟩,⟨Z1996,Z5569,Z1996,Z1996⟩,⟨Z2645,Z5857,Z2645,Z2645⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3715,(R (R Z7631 u64 64) u128 128),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1411 u92 92),Z4651,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2197,Z5635,Z2197,Z2197⟩,⟨Z2793,Z6228,Z2793,Z2793⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3883,(R (R Z7829 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5338,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2299 45),Z5701,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2947,Z6640,Z2947,Z2947⟩⟩,⟨⟨Z1022,Z4444,Z1022,Z1022⟩,⟨Z1845,Z5404,Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z5780,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3050,(R (R (R Z6862 u40 40) u64 64) u128 128),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R (R Z7342 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1234,Z4563,Z1234,Z1234⟩,⟨(R Z2082 u72 72),Z5587,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2666,Z5968,Z2666,Z2666⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3761,(R Z7733 u40 40),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z4679,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨Z2231,Z5651,Z2231,Z2231⟩,⟨Z2818,Z6412,Z2818,Z2818⟩⟩,⟨⟨(R u86 Z926 86),(R Z4284 u103 103),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨(R u45 Z2330 45),(R Z5717 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2978,(R (R Z6708 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z4471,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1861,Z5511,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z5800,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3092,(R (R Z6970 u64 64) u128 128),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u128 128),Z7108,(R u65 Z21 65)⟩,⟨(R u86 Z1142 86),Z4503,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1930,Z5531,Z1930,Z1930⟩,⟨Z2575,(R Z5824 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R Z191 u76 76),Z3620,(R (R Z7500 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1341,Z4596,Z1341,Z1341⟩,⟨Z2156,Z5607,Z2156,Z2156⟩,⟨(R u113 Z2720 113),Z6088,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z558,Z3823,(R Z7770 u40 40),Z558⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4709,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2252 12),Z5671,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2869,Z6536,Z2869,Z2869⟩⟩,⟨⟨Z984,Z4384,Z984,Z984⟩,⟨Z1782,Z5375,Z1782,Z1782⟩,⟨(R u45 Z2393 45),Z5740,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3005,Z6797,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R Z7180 u40 40),(R u1 Z40 1)⟩,⟨Z1178,Z4526,Z1178,Z1178⟩,⟨Z1965,Z5553,Z1965,Z1965⟩,⟨(R u113 Z2613 113),Z5844,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3674,Z7572,(R (R Z295 u72 72) u78 78)⟩,⟨(R u28 Z1370 28),(R Z4628 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2179,Z5623,Z2179,Z2179⟩,⟨(R u86 Z2770 86),Z6172,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3866,(R (R (R Z7802 u40 40) u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1557 29),Z4732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2276,Z5688,Z2276,Z2276⟩,⟨(R u49 Z2895 49),Z6596,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1001,Z4426,Z1001,Z1001⟩,⟨Z1821,(R Z5391 u103 103),Z1821,Z1821⟩,⟨(R u80 Z2468 80),(R Z5761 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3035,Z6841,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z88,Z3433,(R Z7270 u40 40),Z88⟩,⟨(R u8 Z1207 8),Z4544,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2001 u40 40),Z5573,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2650,Z5861,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z421 1),Z3722,(R (R Z7659 u64 64) u128 128),(R u1 Z421 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z4659,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2205,Z5639,Z2205,Z2205⟩,⟨Z2801,Z6256,Z2801,Z2801⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3946,(R (R Z7842 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z5342,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2313 109),Z5705,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2958,(R (R Z6652 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z1031,Z4452,Z1031,Z1031⟩,⟨Z1849,Z5408,Z1849,Z1849⟩,⟨(R u113 Z2511 113),Z5784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3055,(R (R Z6873 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R (R Z7369 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u86 Z1242 86),Z4572,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u45 Z2095 45),Z5591,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2670,Z5996,Z2670,Z2670⟩⟩,⟨⟨Z495,Z3765,(R (R Z7740 u64 64) u128 128),Z495⟩,⟨(R u29 Z1468 29),Z4684,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R Z5655 u103 103),Z2236,Z2236⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨Z936,Z4295,Z936,Z936⟩,⟨Z1736,Z5359,Z1736,Z1736⟩,⟨(R u45 Z2334 45),Z5722,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2985,(R Z6723 u40 40),Z2985,Z2985⟩⟩,⟨⟨(R u86 Z1122 86),Z4476,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1865,Z5515,Z1865,Z1865⟩,⟨(R u49 Z2528 49),Z5804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7000 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R (R Z7117 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u86 Z1146 86),Z4510,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z1946 u40 40),Z5535,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2579 49),(R Z5829 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3639,(R (R Z7530 u64 64) u128 128),(R Z218 u13 13)⟩,⟨Z1352,Z4604,Z1352,Z1352⟩,⟨Z2161,Z5611,Z2161,Z2161⟩,⟨Z2736,Z6120,Z2736,Z2736⟩⟩,⟨⟨(R u12 Z569 12),Z3830,Z7777,(R u12 Z569 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4714,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u12 Z2257 12),Z5675,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2876,Z6552,Z2876,Z2876⟩⟩,⟨⟨Z989,(R Z4392 u103 103),Z989,Z989⟩,⟨Z1789,Z5379,Z1789,Z1789⟩,⟨(R u109 Z2411 109),Z5747,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3012,Z6806,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R (R Z7226 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1186,Z4530,Z1186,Z1186⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z5849,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3682,Z7602,(R u8 Z310 8)⟩,⟨Z1402,(R Z4636 u103 103),Z1402,Z1402⟩,⟨Z2183,(R Z5627 u103 103),Z2183,Z2183⟩,⟨(R u86 Z2775 86),Z6200,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3875,(R Z7808 u40 40),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1580 93),Z5330,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2285,Z5693,Z2285,Z2285⟩,⟨(R u113 Z2921 113),(R Z6608 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u28 Z1006 28),Z4434,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1828,(R Z5396 u103 103),Z1828,Z1828⟩,⟨(R u80 Z2476 80),(R Z5767 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3042,Z6849,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,(R (R Z7282 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u8 Z1218 8),Z4550,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2068,Z5578,Z2068,Z2068⟩,⟨Z2654,Z5868,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3737,Z7667,(R u65 Z446 65)⟩,⟨(R u28 Z1420 28),Z4664,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2212,Z5643,Z2212,Z2212⟩,⟨Z2805,Z6272,Z2805,Z2805⟩⟩,⟨⟨Z907,Z4262,(R (R Z7851 u64 64) u128 128),Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2318 109),(R Z5709 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2963,(R (R Z6672 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z1038,Z4458,Z1038,Z1038⟩,⟨Z1853,Z5412,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z5789 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u28 Z3062 28),(R Z6893 u40 40),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R Z7374 u40 40),Z141⟩,⟨(R u93 Z1281 93),Z4577,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5595,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2674,Z6012,Z2674,Z2674⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3773,(R Z7744 u40 40),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1476 29),Z4692,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,Z5659,Z2240,Z2240⟩,⟨(R Z2837 u103 103),Z6444,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z957,Z4302,Z957,Z957⟩,⟨Z1751,Z5363,Z1751,Z1751⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5726 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2989,(R Z6740 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u86 Z1128 86),(R Z4484 u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1869,Z5519,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z5811,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7010 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3237,(R Z7145 u40 40),(R u65 Z29 65)⟩,⟨Z1155,Z4515,Z1155,Z1155⟩,⟨Z1951,Z5539,Z1951,Z1951⟩,⟨(R u49 Z2589 49),(R Z5835 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),Z4612,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2170,Z5615,Z2170,Z2170⟩,⟨Z2751,(R Z6140 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3847,(R (R Z7790 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z4722,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u12 Z2261 12),Z5679,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2885,(R (R Z6567 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z993,Z4408,Z993,Z993⟩,⟨Z1811,Z5383,Z1811,Z1811⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5751,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3026,Z6812,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,Z7254,(R u65 Z64 65)⟩,⟨Z1194,Z4535,Z1194,Z1194⟩,⟨Z1974,(R Z5563 u103 103),Z1974,Z1974⟩,⟨Z2635,Z5853,Z2635,Z2635⟩⟩,⟨⟨(R u8 Z354 8),Z3707,(R (R Z7617 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R Z1407 u92 92),(R Z4644 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2187,(R Z5631 u103 103),Z2187,Z2187⟩,⟨(R u86 Z2779 86),Z6212,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3879,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5334,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2293 u76 76),Z5697,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2934 113),(R Z6624 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1016,(R Z4438 u103 103),Z1016,Z1016⟩,⟨Z1838,Z5400,Z1838,Z1838⟩,⟨(R u49 Z2492 49),Z5775,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3046,(R Z6856 u40 40),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R (R Z7292 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u86 Z1228 86),Z4556,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5583,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2662,Z5872,Z2662,Z2662⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3756,Z7676,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u28 Z1424 28),Z4672,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2224,Z5647,Z2224,Z2224⟩,⟨Z2809,Z6288,Z2809,Z2809⟩⟩,⟨⟨(R u86 Z922 86),Z4273,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2323 109),Z5713,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2972,Z6692,Z2972,Z2972⟩⟩,⟨⟨Z1042,Z4466,Z1042,Z1042⟩,⟨Z1857,Z5416,Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R Z5795 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u28 Z3072 28),(R (R Z6916 u64 64) u128 128),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3591,(R (R Z7382 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1293 93),Z4584,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5599,Z2133,Z2133⟩,⟨Z2678,(R (R Z6028 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u12 Z516 12),Z3795,(R (R Z7753 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u93 Z1486 93),Z4699,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z5663,Z2244,Z2244⟩,⟨Z2841,(R Z6464 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z962,Z4309,Z962,Z962⟩,⟨Z1756,Z5367,Z1756,Z1756⟩,⟨(R u109 Z2358 109),(R Z5731 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2993,(R Z6756 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R u86 Z1134 86),Z4491,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u45 Z1880 45),Z5523,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2552 113),Z5815,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40288 ok40288)
