import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s33878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 1062977064938602600) (lf 57349)) (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412670170696942895236) (lf 9150404814656219037748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 16845668388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13422895238) (lf 3449251) (lf 8707691955289546227748) (lf 13422895238)) (node (lf 7717953587) (lf 9298059818845317169180) (lf 7717953587) (lf 7717953587)) (node (lf 129756131049612) (lf 9371846814931498893376) (lf 129756131049612) (lf 129756131049612)) (node (lf 132506990739632) (lf 1269840) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 954862087049461892) (lf 138546787147816) (lf 135252279214136) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 1135012667535654952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745097) (lf 9150666042126304673878) (lf 1745097) (lf 1745097)) (node (lf 9372063017957968363702) (lf 7305658325498614562824) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30239724216359) (lf 954868685058244672) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559221) (lf 9371846803936382615596) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 85222218645526) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 7231952416195958210572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7305793440084505690132) (lf 1597587)) (node (lf 105015240155303) (lf 1116978477548240924) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 8855355988668131672116) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 16845684774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 3473791) (lf 828753596270444582) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 9150666030031676768320) (lf 7583965261) (lf 7583965261)) (node (lf 112434676557187077582389332) (lf 16375832692) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825393673) (lf 1135001675037114412) (lf 15838576720) (lf 3825393673)) (node (lf 4362543145) (lf 1117009263874179112) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 1130484879457419272) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 8560117987306438590472) (lf 16712130793) (lf 16712130793))) (node (node (lf 26940786663433) (lf 954873077803057219) (lf 26940786663433) (lf 26940786663433)) (node (lf 516151) (lf 9298276000423524368428) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 138004279705704) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1044916486940721172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 91269531746326) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13490512009) (lf 7527136373262611120182) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 11812429872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95667109314694) (lf 918820090991370268) (lf 101166881374256) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 819750793317302312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 8855401035659521736776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618513108) (lf 1062927586512699400) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312397) (lf 900818892459933748) (lf 10537312397) (lf 10537312397)) (node (lf 516147) (lf 7379481350381815316524) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 1044920334828765192) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 1044909887320621064) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3154485291) (lf 1080976073842098252) (lf 3154485291) (lf 3154485291)) (node (lf 1441187619047702584) (lf 9150449847353957941294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487820840) (lf 1130504671472320532) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 891802895702868004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 1044917583902015510) (lf 10134610055)) (node (lf 4362477609) (lf 7527091322972686172188) (lf 4362477609) (lf 4362477609)) (node (lf 59928820162629) (lf 9150539923744552026166) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856716849) (lf 1130534361507938372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 95668450738216) (lf 107764488110136) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1116991671687872552) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585891350) (lf 9298122895628379537484) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 113038991888536552793096246) (lf 7305586267904576503816) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 9150404810258172526636) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 792718755963994124) (lf 7852630117) (lf 7852630117)) (node (lf 140204511772862) (lf 9530605580) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 90673421184014633310388236) (lf 1080981569252753494) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 1130533258909286422) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440961) (lf 11812323376) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 15973073006) (lf 1138821)) (node (lf 8707709976289488486540) (lf 1144052852273938499) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873101) (lf 1130504672680280102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 3219847) (lf 11006509092) (lf 13624254603)) (node (lf 12282388627) (lf 9150503880653881835548) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 9150503900445091135552) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 712727) (lf 810742501865848876) (lf 1044942872669454404) (lf 712727)) (node (lf 31339772813353) (lf 963880277192015912) (lf 31339772813353) (lf 31339772813353)) (node (lf 136353804878024) (lf 9372062999808240975958) (lf 136353804878024) (lf 136353804878024)) (node (lf 9372058511608756486326) (lf 8781397851398063046664) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 1080969474624847936) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 9150503889449974857772) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 137999850520614) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 8707691942095406694412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 131404458762415) (lf 6641602571436743295004) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259986953) (lf 9150539922645040398388) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167084) (lf 1130511270421233712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 101166210285606) (lf 112711552966797)) (node (lf 134702591025331) (lf 783720896249823272) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438002440724053245970) (lf 9372062987713613070400) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 6493884492663606050824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 153935386165268) (lf 864786796906020910) (lf 129757942218856) (lf 153935386165268)) (node (lf 106115288719541) (lf 1117010363385823272) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 747682759421771784) (lf 6241755165) (lf 6241755165)) (node (lf 136905641238713) (lf 9076626821371245559816) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112241161) (lf 1117002666804314179) (lf 57727112241161) (lf 57727112241161)) (node (lf 1040447) (lf 8855247898978539700270) (lf 1040447) (lf 1040447)) (node (lf 15503777959) (lf 138005085012084) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 792716007319142422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 7231952421693516349462) (lf 13221666949)) (node (lf 3288719405) (lf 7895990175650529263644) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1044936279022436408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219401) (lf 954870333855924252) (lf 1107982273275887664) (lf 5436219401)) (node (lf 1499191) (lf 954858784151683112) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 9150666034429723279432) (lf 16443416787) (lf 16443416787)) (node (lf 9298262528114529304756) (lf 6051198663690790535176) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2342934) (lf 954862087988478004) (lf 2342934) (lf 2342934)) (node (lf 11585104751533025017898) (lf 8855220876281263800364) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 114852565098911132447113276) (lf 8707908112678497615880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772000427) (lf 1135019269370642508) (lf 15772000427) (lf 15772000427)) (node (lf 12953575609) (lf 7896107279136445759534) (lf 12953575609) (lf 12953575609)) (node (lf 108807751488355205353373736) (lf 1130537656821645332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391797) (lf 792724803412164646) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 130851950936086) (lf 13355901063)) (node (lf 91882494649641645491191848) (lf 9297978754052024352796) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100344827939109294114947140) (lf 9371909859828724056118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 16845930564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704687637) (lf 109962102112296) (lf 1044936275599687736) (lf 5704687637)) (node (lf 101717107859607) (lf 918834384642424872) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 9372026965513663807564) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672231) (lf 9076473698983914684424) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88255274414894044227608610) (lf 963870386754863158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9224227824150015983770) (lf 7822284272944942678060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 882790748511567884) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 6789068428839538032652) (lf 3416479) (lf 3416479))) (node (node (lf 97318390292621) (lf 1135024764781297750) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 16845553686) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1044936278150021176) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 675621313334919188) (lf 1138823)) (node (lf 61026184060967) (lf 810733698323644444) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023044231) (lf 9371810779537410097204) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900154029) (lf 137999850012710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 134151425392676) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 8855392004271011168284) (lf 29140480991253) (lf 29140480991253)) (node (lf 183625824469066) (lf 8855392024062220468288) (lf 183625824469066) (lf 183625824469066)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 900814488306475052) (lf 129755526299716) (lf 118209782145159)) (node (lf 3825655849) (lf 1144024264971190312) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 9372081028500401651824) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 792708306576998408) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980091053) (lf 9371900847131911159852) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 138001058480184) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 8560181039900245147660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 127553281785876) (lf 4630618117)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 9298122882434240004148) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856929839) (lf 138000521101360) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828892453707914) (lf 783712101566103580) (lf 8707908129171172032550) (lf 918828892453707914)) (node (lf 103916265447573) (lf 900814488306286632) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 8855355999663247949896) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 666610819303374856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269907) (lf 963865983540813870) (lf 1269907) (lf 1269907)) (node (lf 105565532897460) (lf 1135039055815114792) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 828747552714588168) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 8560172030501967134728) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 1144024264971190339) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642341) (lf 2056334) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 82472902197270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 8781478923887937257494) (lf 4764803079)) (node (lf 4362477615) (lf 9371729701549977747484) (lf 4362477615) (lf 4362477615)) (node (lf 630859) (lf 7896107283534492270646) (lf 630859) (lf 630859)) (node (lf 1144046262788341934) (lf 1130537659237564472) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 149538950479880) (lf 1116982328255512604) (lf 9076870037741356564528) (lf 149538950479880)) (node (lf 65424767508503) (lf 1144009971319816232) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 9372062992111659581512) (lf 16443416725) (lf 16443416725)) (node (lf 66528440377431) (lf 7231790284410349322248) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1581213) (lf 963869282075697204) (lf 1581213) (lf 1581213)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 16845438984) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 129751499767816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 12953526449) (lf 9371846805035894243374) (lf 12953526449) (lf 12953526449)) (node (lf 136905372803301) (lf 747682760361295894) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 1071947980309643302) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73733) (lf 3277173) (lf 8707610890496253411364) (lf 73733)) (node (lf 132504104607917) (lf 7896071240443822080028) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939107644646129676) (lf 9298276005921082507318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107241) (lf 13288824902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283283) (lf 116559171977256) (lf 1107986671322398776) (lf 117110136283283)) (node (lf 135801968418967) (lf 1116992771199516712) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 6789140484234552836104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 1116992771199623222) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 9298023798844391161900) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 1130531059214909452) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8559964867118130970636) (lf 3547567) (lf 3547567))) (node (node (lf 103915728511141) (lf 1144031961552699459) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115941660810297348) (lf 9298276001523035996206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 1130500274499485732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 12349194296) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 9002803822876323872788) (lf 1204363)) (node (lf 11142328850567662002214) (lf 918820090991149084) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486466154191170060422) (lf 9150485879449511854132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091597) (lf 1130534359494672422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167751181) (lf 3359103) (lf 8707655927592038826022) (lf 5167751181)) (node (lf 33538661720085) (lf 9150548916650155622428) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965257) (lf 8855401031261475225664) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 1130537662861443182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870385950048390) (lf 963864884029186092) (lf 13288210502) (lf 963870385950048390)) (node (lf 4362543157) (lf 1117004865827602472) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130480481410842632) (lf 1728667) (lf 1728667)) (node (lf 1693419988130267192) (lf 96766150443016) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 31338833174565) (lf 1144019866924638272) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 138001998004294) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 127552744914956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 90170020102166) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 9150359765465805717532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13490512069) (lf 9372026952319524274228) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 1071953478740197424) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597698182) (lf 864776894858919964) (lf 828759093828583472) (lf 9597698182)) (node (lf 103915996881045) (lf 1080958476085461032) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 7896161336625625464904) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 792711608869978120) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279072873654419468) (lf 1135002774548742190) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 136352328261812) (lf 1144052852273938472) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892581) (lf 891797947497889800) (lf 1892581) (lf 1892581)) (node (lf 2089211) (lf 891787498379329544) (lf 2089211) (lf 2089211))) (node (node (lf 57728186064937) (lf 954875284275494988) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 747682760227078164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 10067492886) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 882787995705966614) (lf 9597689991)) (node (lf 3288703017) (lf 8855247889082935050268) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 1130512371275055172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 882806687403638840) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 918833285130780712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 9150539935839179931724) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 9002677715489687502856) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 352291) (lf 1116991671687995444) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 9150395803058917769260) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1130484879725854732) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529086) (lf 675618018826567692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 59926672416781) (lf 1135023662652096579) (lf 59926672416781) (lf 59926672416781)) (node (lf 581699) (lf 9298077843139431333934) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 1130512368188047382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522875) (lf 96766553358384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9195012228) (lf 3342711) (lf 8707655926492527198244) (lf 9195012228)) (node (lf 131954281685166) (lf 7822320292945868685340) (lf 131954281685166) (lf 131954281685166)) (node (lf 130305886871693) (lf 7896107289032050409536) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990184) (lf 138004547862608) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283269) (lf 131954482479144) (lf 9003056044246666379320) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 954868679756480552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150857) (lf 9298239993616737894484) (lf 14430150857) (lf 14430150857)) (node (lf 140204310323383) (lf 90169080578056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1026915284114751620) (lf 900825483422752832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1130538755796418572) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 90169349013516) (lf 3440913) (lf 3440913))) (node (node (lf 130304812916909) (lf 1135039055815114819) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377247941) (lf 7379517383576880857140) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478765) (lf 1044925283906158628) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211591) (lf 13288718406) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 1099005861957632104) (lf 286725)) (node (lf 6936768500368374268044) (lf 1144050655733727352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670172895966150788) (lf 7379562419573154644020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016824881924623630630988) (lf 792724804284579878) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13422895236) (lf 3473785) (lf 8781478931584518651940) (lf 13422895236)) (node (lf 12282405043) (lf 9371846795140289593372) (lf 12282405043) (lf 12282405043)) (node (lf 1062962225558880396) (lf 7822338327135587500096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913395) (lf 2056272) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 139648916504616) (lf 891820483728162884) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 1144019866924613672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 9298239994716249522262) (lf 2040021) (lf 2040021)) (node (lf 9372063017957968232630) (lf 747672310303211528) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811084653856798556166) (lf 954868679756505152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 137998776778774) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 7305739392490930634764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 882786896194338836) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 1134992876326158364) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 9150503893848021368884) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 828759098861748272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 3506559) (lf 8560118003799113007142) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 9372026939125384740892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965257) (lf 9298239982621621616704) (lf 7583965257) (lf 7583965257)) (node (lf 112434676557187077582389300) (lf 16846323828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825377289) (lf 1144008874291871788) (lf 1108016358136594512) (lf 3825377289)) (node (lf 66524816023593) (lf 1135023662652096552) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 698140414741495816) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 8707691939896383438856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727649128487) (lf 963880277192015939) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523341879) (lf 9372062976718496792620) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 138004548141164) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1098959682469265428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 6789194535126662774806) (lf 11074117765)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 7822284278442500816950) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192058031) (lf 16845766704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288440841) (lf 918841536836894748) (lf 9002893910262034235440) (lf 3288440841)) (node (lf 9002839869819446395028) (lf 864786790262095912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 9150548940839411433544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513076) (lf 1098956383531728904) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861581) (lf 900818886352986164) (lf 12684861581) (lf 12684861581)) (node (lf 516139) (lf 7527055302971760164908) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 1130531058946473992) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 1071931485487497224) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7181017131) (lf 1117004868713644108) (lf 7181017131) (lf 7181017131)) (node (lf 1441187619047702576) (lf 9371810776238875213870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807456308923179341512744) (lf 891797948303196180) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506479) (lf 1044925283033743396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 10066984982) (lf 11208351879)) (node (lf 62126769446953) (lf 7896026204447548293148) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 1130537660042870852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 98966985670696) (lf 891813886658396216) (lf 1220629)) (node (lf 105015777091751) (lf 1135006070465789992) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 9371909871923351961676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204444672243) (lf 675614716265152520) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 9371765739143089799212) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 1130500272888872972) (lf 7315693637) (lf 7315693637)) (node (lf 140204511707326) (lf 5534689831825006821388) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 90673421238059478307651596) (lf 1080981565829988419) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 1107970730551590934) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473729) (lf 882806691564388408) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 16375726196) (lf 1204357)) (node (lf 8707709974640019669132) (lf 1144052856904466556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023060679) (lf 8855301945472603127860) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 1130511269750145062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3375485) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 16308953267) (lf 9298077833243826683932) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 9298077853035035983936) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 819749701120606252) (lf 1098986069003206724) (lf 5838921751)) (node (lf 3825655861) (lf 1080973869248479272) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 9372081014206750490710) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 91268592222216) (lf 2039929) (lf 2039929))) (node (node (lf 127005875364007) (lf 1080969471201927232) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 9298077842039919706156) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 96767426281520) (lf 7986864231) (lf 7986864231)) (node (lf 3375389) (lf 9076626823570268815372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 1044916484390387732) (lf 2483101701)) (node (lf 131403519221903) (lf 6715389547731715719196) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 9371900851529957670964) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855504637150434525356) (lf 891809493645049904) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774704907278172292) (lf 774704902311346204) (lf 108862791794726) (lf 774704907278172292)) (node (lf 99517816152213) (lf 810742494416699432) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 9372081002112122585152) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 6789032397843495747592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 153935386165256) (lf 864786790463569966) (lf 135255500439656) (lf 153935386165256)) (node (lf 136901614297269) (lf 1135024762163740712) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 1130494775062216712) (lf 8389369885) (lf 8389369885)) (node (lf 16712114361) (lf 101164197019656) (lf 16712114361) (lf 16712114361))) (node (node (lf 31339370061861) (lf 1117002671837872200) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575607) (lf 9150395804158429397038) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 138005219229814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 828744804338171926) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 7305739397988488773654) (lf 13221798021)) (node (lf 62125695688749) (lf 8855220867485170778140) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638012041) (lf 9371810780636921724982) (lf 15638012041) (lf 15638012041)) (node (lf 1144046262788374758) (lf 1130531062167699512) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 149536802701320) (lf 963856087936163868) (lf 11811815472) (lf 149536802701320)) (node (lf 31339772796967) (lf 1080959575597105192) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9298239987019668127816) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 6124985639985762959368) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 19193643030) (lf 954862082686738484) (lf 19193643030) (lf 19193643030)) (node (lf 1564861) (lf 9150368781461153497132) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1130537656016338952) (lf 1990891) (lf 1990891)) (node (lf 139105000128748) (lf 8781695088973470040072) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 11745452171) (lf 1144026466477916236) (lf 11745452171) (lf 11745452171)) (node (lf 12953575601) (lf 8855337970971087274030) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803303) (lf 10403086356) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 828753600431194150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 6494001601647080685604) (lf 13356032135)) (node (lf 106114751783085) (lf 7379562406379015110684) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 9150666024534118629430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510795824) (lf 108862053679174) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46732801187861) (lf 109964249595944) (lf 1062950674377605176) (lf 46732801187861)) (node (lf 135802102669479) (lf 954863182198259752) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 9298276018015710412876) (lf 16577650887) (lf 16577650887)) (node (lf 140204444672215) (lf 82472499068936) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274378863047984037892) (lf 963870381587324982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1130511268005314572) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 666609716033650700) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577771) (lf 1135024762163740739) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734412128261) (lf 9150666020136072118318) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 1071957875914293304) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 82473304375316) (lf 1204359)) (node (lf 11142112670088899674150) (lf 819740897712603164) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1035945575462789314) (lf 7527172400960118521908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091621) (lf 1044926383417786406) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3473789) (lf 6789194543922755797030) (lf 1155085)) (node (lf 31339638464533) (lf 9150539909450900865052) (lf 31339638464533) (lf 31339638464533)) (node (lf 183625824469062) (lf 9150539929242110165056) (lf 183625824469062) (lf 183625824469062)) (node (lf 68727597867123) (lf 1130537662727225452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100065692762246) (lf 918828892922937388) (lf 134153572876356) (lf 100065692762246)) (node (lf 66524279136297) (lf 954875276826345512) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558312547454173258) (lf 9372081032898448162936) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 66528306077753) (lf 8560081958509419560968) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035923583015338118) (lf 1135012667535679552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16980091037) (lf 8855401020266358947884) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 107762542559300) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 9395896332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 134150351650836) (lf 2483200005)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 12101532530700077023300) (lf 9371909858729212428340) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8523751535) (lf 1044931880975925296) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 127554489745446) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 918828887084204072) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9150503904843137646664) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 675618018558132232) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269899) (lf 1080959579020197934) (lf 1269899) (lf 1269899)) (node (lf 1116998273120780468) (lf 1144046255204073512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876611) (lf 1130504670667014152) (lf 876611) (lf 876611)) (node (lf 1024123) (lf 8707745983091911983112) (lf 1024123) (lf 1024123))) (node (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 62129454227529) (lf 698140415546802196) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326247) (lf 1044917586452348950) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 9002839852772854530070) (lf 2617434119)) (node (lf 62126769446959) (lf 7084360458003596869660) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 8855337975369133785142) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 12349300792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023082331209736) (lf 1116978477548462108) (lf 130853695766576) (lf 1225023082331209736)) (node (lf 65424633159703) (lf 819754091852234792) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9372081006510169096264) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440377399) (lf 7305577260705321746440) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1573020) (lf 963877534721294388) (lf 1573020) (lf 1573020)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 85221681758220) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 130851011411976) (lf 2089087) (lf 2089087))) (node (node (lf 26941055131685) (lf 1080980466318344259) (lf 26941055131685) (lf 26941055131685)) (node (lf 869299194305118384) (lf 7822338317239982850094) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132506789388489) (lf 1130500273559961622) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 11141234726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335881) (lf 3162487) (lf 91270471270436) (lf 335881)) (node (lf 105564995961004) (lf 8855301932278463594524) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114897932) (lf 9372062982216054931510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107185) (lf 16845946950) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626117) (lf 116553870237736) (lf 12348686392) (lf 99516339626117)) (node (lf 105015642742935) (lf 1144014369366392872) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9298122900026426048596) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 8560027915313891016712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229436549) (lf 1135007172595253302) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 1130533258238197772) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 82472767504396) (lf 3383707) (lf 3383707))) (node (node (lf 97318390243469) (lf 1117024659922944112) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747322053) (lf 9372062977818008420398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 828752501791981604) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 107761669636164) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 96766955749396) (lf 1335435)) (node (lf 97318524510375) (lf 954848888546983964) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035945575395639430) (lf 9298059832039456702516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091565) (lf 1130537658029604902) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 3383707) (lf 9002803832771928522790) (lf 42334217805837)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 663625) (lf 9150548936441364922432) (lf 663625) (lf 663625)) (node (lf 68727597867061) (lf 1130538762373087342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959222406) (lf 1080958479508570156) (lf 127556637229126) (lf 117659959222406)) (node (lf 66524816023605) (lf 1135019264605519912) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 85221681725448) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 7231952413996934955016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 918844280247222339) (lf 22542605918217) (lf 22542605918217)) (node (lf 532543) (lf 9150666019036560490540) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 10403037264) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 675621317495668756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 6494001593950499291158) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 9297933718055750565916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 9298276004821570879540) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735087) (lf 1130534360165761072) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 900805692213452828) (lf 8560118009296671146032) (lf 95667109314694)) (node (lf 134702322458773) (lf 1116987273641295912) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 8855392028460266979400) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 828740405889007624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072875734867988) (lf 1144009973803499566) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 1130512367248523272) (lf 1925349) (lf 1925349)) (node (lf 2056435) (lf 8560181037701221892104) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128457) (lf 963882476215304259) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738222010417) (lf 7527136368864564609070) (lf 35738222010417) (lf 35738222010417)) (node (lf 66528037642281) (lf 1130494775867523092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506477) (lf 747687707626749988) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 4362477613) (lf 9150395794262824747036) (lf 4362477613) (lf 4362477613)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946225) (lf 107762542051396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 1144000075715338268) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 954862082686615592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 9371900864724097204300) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 81372987424776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 417827) (lf 1116999922052169780) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 7379517379178834346028) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 698140415009931276) (lf 7852597349) (lf 7852597349)) (node (lf 140204310388927) (lf 792711609138413580) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 614467) (lf 9371864819434403758126) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 85222218137622) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 1044931880103510064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3375481) (lf 9002803831672416895012) (lf 109960357789828)) (node (lf 131954281685164) (lf 7896107269240841109532) (lf 131954281685164) (lf 131954281685164)) (node (lf 130305886822541) (lf 8855337980866691924032) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587504) (lf 130852286480464) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810733704834072708) (lf 136350381572136) (lf 127555697705016) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 963875879145439272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761481) (lf 9298276022413756923988) (lf 1761481) (lf 1761481)) (node (lf 140204310192311) (lf 6494001586253917896712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682161262724) (lf 900827140743299136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094009373) (lf 8855337969871575646252) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 10403020812) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 6494001588452941152268) (lf 3457297) (lf 3457297))) (node (node (lf 130304007577741) (lf 1144046257687216240) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172896167502018) (lf 7822239241346715402292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930637) (lf 1130533259848810532) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 127552879132752) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 15570419816) (lf 548871)) (node (lf 8707709976289488486564) (lf 1144050653250650179) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 1130500274633703462) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 3539321) (lf 9002839860469435924516) (lf 9597722763)) (node (lf 12148170899) (lf 7896125283639350624284) (lf 12148170899) (lf 12148170899)) (node (lf 129756131000460) (lf 7896125303430559924288) (lf 129756131000460) (lf 129756131000460)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 139646432993320) (lf 8560181070686570725444) (lf 1237015)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 9372026971011221946454) (lf 16711852233) (lf 16711852233)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120682653817520134) (lf 963875879145439267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 7896125292435443646508) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 90170356514852) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 828739302619283468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3473749) (lf 107762072190996) (lf 1089541)) (node (lf 131403519221927) (lf 1144000075715117084) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 7896161325630509187124) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127393965) (lf 1130504673351368752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 3539327) (lf 8781478932684030279718) (lf 112710479093893)) (node (lf 101716973740197) (lf 9298275991627431346204) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9372026958916594040896) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 16846340214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1261038683465875464) (lf 810743601377476654) (lf 16375513168) (lf 1261038683465875464)) (node (lf 8120705081) (lf 1144030862041055272) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 738675560167014408) (lf 6241820701) (lf 6241820701)) (node (lf 16712130745) (lf 8781478916191355863048) (lf 16712130745) (lf 16712130745))) (node (node (lf 31338833174537) (lf 1080973872671359048) (lf 31338833174537) (lf 31338833174537)) (node (lf 516143) (lf 7527082325669036064814) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 130852286742638) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 9933275156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 9076590800270807924758) (lf 13221601413)) (node (lf 26941189365801) (lf 7527055294175667142684) (lf 26941189365801) (lf 26941189365801)) (node (lf 15638012101) (lf 7896071254737473241142) (lf 15638012101) (lf 15638012101)) (node (lf 140203907735727) (lf 1130511270958104632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435924489) (lf 954852741669879836) (lf 108863462883376) (lf 5435924489)) (node (lf 9002857884217955877012) (lf 900815587817930792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 9298122893429356281928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298276040563618382004) (lf 1107963582786486280) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 846763051944411276) (lf 900827139937992756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007679) (lf 7822203208151649861676) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 1098953083654373384) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745468587) (lf 1117004870861127756) (lf 11745468587) (lf 11745468587)) (node (lf 1441187619047669808) (lf 7527172397661583638574) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751456828358694338600) (lf 1044920335634071572) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522863) (lf 1071946880798015524) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 8707908120375079010326) (lf 13355835527)) (node (lf 7583703081) (lf 8855256896282189807644) (lf 7583703081) (lf 7583703081)) (node (lf 59928820162573) (lf 9150548930943806783542) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695729) (lf 1130538759554515012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3557007381) (lf 100066497314856) (lf 8560181064089500958776) (lf 3557007381)) (node (lf 105015777091735) (lf 864791188308672552) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 9150666036628746534988) (lf 14430134471) (lf 14430134471)) (node (lf 136905775538391) (lf 8559964864919107715080) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 864791188510081078) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 7379562415175108132908) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 828747552983023628) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 90673421238059478307602444) (lf 1117010363385823299) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728707) (lf 9150548926545760272430) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1130538756467507222) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 891813890819145784) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 16509943926) (lf 1335429)) (node (lf 8707709976289488437388) (lf 774704900767809564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118210990497927) (lf 9150449850652492824628) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639757) (lf 891803996086911014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 3391869) (lf 127554355527716) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050588742) (lf 9371864829330008408128) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880243) (lf 15570526312) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 864785697394393132) (lf 13153992772) (lf 5838921751)) (node (lf 4362543159) (lf 1117002666804314152) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 9298276037806919712880) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 6789194527430081380360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875298439) (lf 1116998271643877440) (lf 127005875298439) (lf 127005875298439)) (node (lf 16980091061) (lf 9371864818334892130348) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 138000521609264) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 101164465455116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9932767252) (lf 4630585349)) (node (lf 96218744414351) (lf 7084324429206577840156) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 8855401024664405458996) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 1130512369932877872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 878296495806578716) (lf 1071947978161913894) (lf 918820095354028164)) (node (lf 134702322573461) (lf 819749693805658152) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 7822338331533634011208) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 8707493781512778776584) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 153935386148872) (lf 954858789453594670) (lf 135255768875116) (lf 153935386148872)) (node (lf 136902151184567) (lf 1144031961552699432) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 792718755695558664) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 7305793433487435923464) (lf 16712016057) (lf 16712016057))) (node (node (lf 26940786647049) (lf 1135017065582231619) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575599) (lf 9297969756748374245422) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1269902) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 882787999866716182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3342691) (lf 828744800177422358) (lf 1105927)) (node (lf 35737416622121) (lf 9150368772665060474908) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044945627757707400) (lf 7527172402059630149686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080995317913796782) (lf 1130533261190987832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 149538950184968) (lf 1080953531236483100) (lf 127555160834096) (lf 149538950184968)) (node (lf 31339772698647) (lf 1116988373152940072) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 9372026963314640552008) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 6493920521460625080328) (lf 2023543) (lf 2023543))) (node (node (lf 2342974) (lf 954870335466537012) (lf 2342974) (lf 2342974)) (node (lf 1548467) (lf 9297942734051098345516) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 139105000128700) (lf 127552476479496) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15772016811) (lf 963886879429279828) (lf 15772016811) (lf 15772016811)) (node (lf 12953559225) (lf 9150485876150976970798) (lf 12953559225) (lf 12953559225)) (node (lf 132506789404873) (lf 16845537300) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506485) (lf 91268995219494) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 132503030849709) (lf 7527136358968959959068) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827885064449117683724) (lf 9298239977124063477814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488242360368) (lf 138001997496390) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339626131) (lf 112155286634531) (lf 1071957873766563896) (lf 99516339626131)) (node (lf 100617327796375) (lf 963870381587218472) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430036119) (lf 9372062994310682837068) (lf 14430036119) (lf 14430036119)) (node (lf 140204444672183) (lf 6125057697579801018376) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414891845003001860) (lf 1080963977066709046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 85221547048972) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 81373255860236) (lf 3482023) (lf 3482023))) (node (node (lf 95119232770189) (lf 1135024766928781398) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115943860034904130) (lf 9298239972726016966702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 1098979473678565432) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 6789149498030877360148) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 864776894657396764) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 963880284776317062) (lf 7822320306140008218676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057823949) (lf 1130531060959739942) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3020136461) (lf 3506557) (lf 792724799251415078) (lf 3020136461)) (node (lf 64325255864357) (lf 9371900838335818137628) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 9298113881832055013440) (lf 7583965261) (lf 7583965261)) (node (lf 68727329415253) (lf 15838961772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117657878806662) (lf 918828887084392492) (lf 1044943972181082182) (lf 117657878806662)) (node (lf 8120639543) (lf 963882476215304232) (lf 8120639543) (lf 8120639543)) (node (lf 1728715) (lf 10403037307) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583224) (lf 8707655911099364409352) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 138001863786564) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 8707908114877520871436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 6789140491931134230550) (lf 4630683653)) (node (lf 131404458745999) (lf 7895981168451274506268) (lf 131404458745999) (lf 131404458745999)) (node (lf 12101424440460528091144) (lf 9150666023434607001652) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826572574767) (lf 1130531061630828592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707908) (lf 819744752848519196) (lf 9076897053841562697766) (lf 918828892453707908)) (node (lf 134702591025317) (lf 954857684640038952) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 9298077857433082495048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 738668413341433864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 136351858475188) (lf 1135043453861691432) (lf 136351858475188) (lf 136351858475188)) (node (lf 942147) (lf 882790748243132424) (lf 942147) (lf 942147)) (node (lf 1040507) (lf 9002893888271801679880) (lf 1040507) (lf 1040507))) (node (node (lf 57727112224777) (lf 954875282128011340) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325167) (lf 9297978763947629002798) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 738675560972320788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375405) (lf 1098960781980893206) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 9076626829067826954262) (lf 4764917767)) (node (lf 7583703087) (lf 7379508363183486566428) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 9150485880549023481910) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 16845832248) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 1134996726765027356) (lf 135251742343216) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 864790088797028392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 7896161338824648720460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511271) (lf 666607517010395144) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 303139) (lf 1080962877555081268) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 137998239891468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1720444884832141374) (lf 134149546344456) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 26941055082509) (lf 1117009263874179139) (lf 26941055082509) (lf 26941055082509)) (node (lf 1597507) (lf 7896125293534955274286) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 828747553654112278) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 828759097989333040) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598025) (lf 3211639) (lf 6789194542823244169252) (lf 598025)) (node (lf 131953275027628) (lf 9298023790048298139676) (lf 131953275027628) (lf 131953275027628)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074417) (lf 127553751547984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525670533) (lf 116561319460904) (lf 8707908139066776682552) (lf 117108525670533)) (node (lf 135802505322663) (lf 900825483422728232) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 9371909876321398472788) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 8707601867903835865096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 810742502000967812) (lf 1144014371850010678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 1130534357749841932) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 6493992581253686394892) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577765) (lf 1117024657037197379) (lf 130304007577765) (lf 130304007577765)) (node (lf 125907840344261) (lf 9372080992216517935150) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930667) (lf 1130504672546062372) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 13154500676) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3162451) (lf 828743700665794580) (lf 1597579)) (node (lf 97318524510351) (lf 963856087935942684) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 9371846808334429126708) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049483) (lf 3408255) (lf 9076590809066900946982) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 9371909845535072895004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 925777) (lf 9298122889031309770816) (lf 925777) (lf 925777)) (node (lf 66528305913909) (lf 16846274670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675913) (lf 1080958476085649452) (lf 129755660517446) (lf 1543675913)) (node (lf 3825639465) (lf 1144026463994478632) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 137998239858696) (lf 1663131) (lf 1663131)) (node (lf 16712130805) (lf 7305739390291907379208) (lf 16712130805) (lf 16712130805))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523358271) (lf 9298239971626505338924) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 16845488208) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 792714907807514644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 6789149499130388987926) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 9371720694350722990108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 9372062981116543303732) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 1130537658700693552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11678113930) (lf 900827138327379996) (lf 8707691961886615994416) (lf 11678113930)) (node (lf 6936804533563976614036) (lf 1135001672419213352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9298113886230101524552) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 78074453032968) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279072875734867980) (lf 819754099167117364) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 499763) (lf 6715398563727063498796) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 85221278613512) (lf 1990885) (lf 1990885)) (node (lf 2056427) (lf 9002902895471056437256) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999369) (lf 1080976071694614604) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 7896071250339426730030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500509225) (lf 792718756500865044) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 792723703900536868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 107762206408726) (lf 11208302727)) (node (lf 62126769446957) (lf 9297969746852769595420) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551710789) (lf 8855355989767643299894) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856913489) (lf 1130531062973005892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 94560953106467) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 963869282075574312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1540295949585891398) (lf 8855401037858544992332) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 69826975260727) (lf 6789077433839769534472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 7527091331768779194412) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 1130493675819008012) (lf 7047258181) (lf 7047258181)) (node (lf 140204511772910) (lf 828740406157443084) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 90671650296583557193433100) (lf 1144030862041055299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 1044920335768289302) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 1071953477867782192) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960357789828) (lf 3408249) (lf 96768029491236) (lf 109960357789828)) (node (lf 1466419) (lf 8855337961075482624028) (lf 1466419) (lf 1466419)) (node (lf 129756131049668) (lf 9150485886046581620800) (lf 129756131049668) (lf 129756131049668)) (node (lf 132507124990128) (lf 138004682096720) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954848892909928580) (lf 136352529055784) (lf 8781713129760258621496) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1080969471201902632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040023) (lf 9372062998708729348180) (lf 2040023) (lf 2040023)) (node (lf 135805189939383) (lf 6789149491433807593480) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526040113556504708) (lf 918839888039215168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 9150485875051465343020) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 16845471756) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 6789194529629104635916) (lf 3490065) (lf 3490065))) (node (node (lf 103915460010125) (lf 1135043456478969976) (lf 103915460010125) (lf 103915460010125)) (node (lf 7822338331541218279556) (lf 7896026217641687826484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930605) (lf 1130537657895387172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 135249460641872) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1106053) (lf 3490121) (lf 15838855276) (lf 1106053)) (node (lf 8707655931444491223180) (lf 1144052854756982908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839069255) (lf 7822284277342989189172) (lf 5839069255) (lf 5839069255)) (node (lf 139104396091627) (lf 828753601303609382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3187075) (lf 101166076067876) (lf 11476770955)) (node (lf 16308936883) (lf 8855355975473992138780) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 8855355995265201438784) (lf 5436432455) (lf 5436432455)) (node (lf 16443662547) (lf 1130534363923857512) (lf 16443662547) (lf 16443662547))) (node (node (lf 450583) (lf 783720904101576748) (lf 108864805060676) (lf 450583)) (node (lf 35737953558581) (lf 954873077803057192) (lf 35737953558581) (lf 35737953558581)) (node (lf 2040009) (lf 9298276023513268551766) (lf 2040009) (lf 2040009)) (node (lf 9372063017957162926262) (lf 8707610875103090622472) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980123837) (lf 8855355984270085161004) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 91269868142630) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 8560117989505461846028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3490133) (lf 891794095449096212) (lf 872488965)) (node (lf 105015240155279) (lf 6420241642551826022428) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453641) (lf 8855392017465150701620) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 882802294390292528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 89620666974236) (lf 9002839861568947552294) (lf 112711552835717)) (node (lf 101716973740181) (lf 9372062967922403770396) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9298276011418640646208) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 639588122027458568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 153933104447496) (lf 819750800632234030) (lf 16509747280) (lf 153933104447496)) (node (lf 8120639529) (lf 1080981565829988392) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 1130493675550572552) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 9002839845076273135624) (lf 16712114409) (lf 16712114409))) (node (node (lf 57728185999399) (lf 1080973869248479299) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341871) (lf 7896017207143898185774) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 138004682358894) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 747680011045355542) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 96767089967126) (lf 11074183301)) (node (lf 35737416622125) (lf 7822203199355556839452) (lf 35737416622125) (lf 35737416622125)) (node (lf 13490495625) (lf 8855301946572114755638) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485231) (lf 1130512370469748792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436219405) (lf 954848888547205148) (lf 1044931877553176624) (lf 5436219405)) (node (lf 9002857885867424645268) (lf 918829986595848232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 9371909869724328706120) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150688575524852891828) (lf 9530572808) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 19193643030) (lf 918833290969448500) (lf 19193643030) (lf 19193643030)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 9127460872) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611234443) (lf 1135019264605519939) (lf 11611234443) (lf 11611234443)) (node (lf 1441187618913452080) (lf 7822320302841473335342) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 108807751488355205487591464) (lf 1130531059751780372) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244337) (lf 11007016996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 127553416003606) (lf 11208417415)) (node (lf 7583834161) (lf 9150404801462079504412) (lf 7583834161) (lf 7583834161)) (node (lf 59928551661581) (lf 9298122883533751631926) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722499121) (lf 13154607172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704491029) (lf 105564055535656) (lf 108863999754296) (lf 5704491029)) (node (lf 135802505339063) (lf 900819985864507432) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650899) (lf 9298239989218691383372) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538359) (lf 8707538817509052563464) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 918834390481076278) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 1130504670935449612) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 97318390292645) (lf 1117010368419266646) (lf 97318390292645) (lf 97318390292645)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 10403102742) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 101164599869496) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 7231799298206673846292) (lf 1597573)) (node (lf 1433647) (lf 783712100156768284) (lf 1433647) (lf 1433647)) (node (lf 127007083520135) (lf 9298023803242437673012) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639725) (lf 91269867634726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 3416479) (lf 9076897052742051069988) (lf 13624500363)) (node (lf 1482805) (lf 7896161312436369653788) (lf 1482805) (lf 1482805)) (node (lf 183623811153990) (lf 7896161332227578953792) (lf 183623811153990) (lf 183623811153990)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 127556503011396) (lf 118209782145171)) (node (lf 66524816023607) (lf 1135017065582231592) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 9372063014101892137072) (lf 1007709) (lf 1007709)) (node (lf 66528440393785) (lf 7305703361494888349704) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 819750800901554310) (lf 1116998268757762112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12684992669) (lf 7896161321232462676012) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 101165472792632) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 107761535320076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 131403384971431) (lf 7379472334386467536924) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 9150548929844295155764) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 96767425773616) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 783715955829489692) (lf 11140726822) (lf 918828891447050372)) (node (lf 103916265447589) (lf 864785690750451752) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 7896125307828606435400) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 76974940848136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286299) (lf 963865988708352046) (lf 1286299) (lf 1286299)) (node (lf 136902151184565) (lf 1117024657037197352) (lf 136902151184565) (lf 136902151184565)) (node (lf 876647) (lf 1130500272620437512) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 882780299124572168) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727649128485) (lf 1135017070347386952) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341567) (lf 7084369475098456277038) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 1163387) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 891795199121473558) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 8707691947592964833302) (lf 2617319431)) (node (lf 3288719401) (lf 9297942725255005323292) (lf 3288719401) (lf 3288719401)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374702) (lf 1130534360702631992) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 149538950479884) (lf 1080949679992627228) (lf 129754184122416) (lf 149538950479884)) (node (lf 65424767508519) (lf 1135002771930857512) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 9298276015816687157320) (lf 14295802005) (lf 14295802005)) (node (lf 69827109511283) (lf 6789068426640514777096) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 19193643030) (lf 963869287243235380) (lf 19193643030) (lf 19193643030)) (node (lf 1548459) (lf 9371729710346070769708) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 10402988040) (lf 1925283) (lf 1925283)) (node (lf 139105000063164) (lf 9003074032256896827400) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8633859947400709554314) (lf 963886874261880899) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953559217) (lf 9298059828740921819182) (lf 12953559217) (lf 12953559217)) (node (lf 136904835915977) (lf 738675561106538518) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 1044926382545371174) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3228021) (lf 8560036937906308562980) (lf 1122313)) (node (lf 132504104607919) (lf 7822284264148849655836) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 9372026953419035902006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312604388730732592) (lf 1130531063107223622) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108525670547) (lf 112163272884264) (lf 1098979471933440056) (lf 117108525670547)) (node (lf 135801968418983) (lf 1080963973643681832) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650839) (lf 8855401042256591503444) (lf 16577650839) (lf 16577650839)) (node (lf 136905775440055) (lf 6493992579054663139336) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 1116992774085738550) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 9150449846254446313516) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 137998105182220) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 6789077436038792790028) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125925) (lf 1144031964036055126) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681079912863791333380) (lf 9372026949020989390894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 792723704772952100) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 1107986672933322808) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 6789194534027151147028) (lf 1597575)) (node (lf 11142328850567662002218) (lf 900805692213231644) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1035937878814244998) (lf 7896107282434980642868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823917) (lf 1130533259983028262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167620109) (lf 3539325) (lf 8560081975002093977638) (lf 5167620109)) (node (lf 64325255864341) (lf 8855401011470265925660) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 9371900858127027437632) (lf 663629) (lf 663629)) (node (lf 64329148440629) (lf 16846258284) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117659959222418) (lf 954857684640227372) (lf 1098987168514834502) (lf 117659959222418)) (node (lf 35737953542185) (lf 1080976068271767592) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 698134917183275016) (lf 2056403) (lf 2056403)) (node (lf 1693419988264484920) (lf 8781442887394336833544) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 26940786663461) (lf 1144019869408149568) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 9298122878036193493036) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 108862054187078) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 9076842996352382992396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 9076536757075279380502) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 8855211860285916020764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12101532526851584983048) (lf 9298239976024551850036) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584210991) (lf 1130533260654116912) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667109314694) (lf 864780749122306076) (lf 135251071254566) (lf 95667109314694)) (node (lf 134702591025301) (lf 963864884028997672) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9371864833728054919240) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 747675612596191240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1279055281468375052) (lf 1116988373153112110) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 136352328261814) (lf 1144050653250650152) (lf 136352328261814) (lf 136352328261814)) (node (lf 106994141370981130044981282) (lf 1130511267736879112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072827) (lf 107761266884616) (lf 2072827) (lf 2072827))) (node (node (lf 31339370061833) (lf 954875276826345539) (lf 31339370061833) (lf 31339370061833)) (node (lf 1144019871287656622) (lf 9371765740242601426990) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 57731139051561) (lf 1130493676355878932) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391789) (lf 1107967981235650582) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 101165136543766) (lf 4765048839)) (node (lf 35737416605737) (lf 7896017197248293535772) (lf 35737416605737) (lf 35737416605737)) (node (lf 1053954476615417994) (lf 9298059833138968330294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856946281) (lf 891820488761327684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 1134992876326379548) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 900818886352863272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8855392030659290234956) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 8559955857719852957704) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 319523) (lf 1116991674574110772) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 1720444884832075838) (lf 135249057988616) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 8855355985369596788782) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 891797948437413910) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 891809492772634672) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899282953) (lf 3252619) (lf 8560081973902582349860) (lf 4899282953)) (node (lf 1080969475564880044) (lf 7527172387765978988572) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 138004279394384) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136348821) (lf 131952334995496) (lf 8781695115361749106744) (lf 117110136348821)) (node (lf 135801968320663) (lf 918839882200645672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761493) (lf 9150666041026793046100) (lf 1761493) (lf 1761493)) (node (lf 140204310323415) (lf 8781388844198808289288) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026919682631049378) (lf 900825489529700416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 1130537656284774412) (lf 15906676901) (lf 15906676901)) (node (lf 3408145) (lf 6789140486433576091660) (lf 3408145) (lf 3408145))) (node (node (lf 103915728511117) (lf 1135039058432458864) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713432342661) (lf 7084369478396991160372) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478797) (lf 882795697320525860) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 108861181263942) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 101165002326036) (lf 1335443)) (node (lf 131403519221931) (lf 1080949679992406044) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453701) (lf 7896125296833490157620) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590605) (lf 11141341222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 3441023) (lf 96768163708966) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 9150666010240467468316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9371909865326282195008) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1130538762775740532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825393685) (lf 1116987276527599660) (lf 15570108496) (lf 3825393685)) (node (lf 8120639541) (lf 1080980466318344232) (lf 8120639541) (lf 8120639541)) (node (lf 137453047988378) (lf 698139315229851656) (lf 137453047988378) (lf 137453047988378)) (node (lf 136905775554745) (lf 828737103596027912) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31339370061863) (lf 954873083104755784) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 127553751859304) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 828743704826544148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 9076545764274534137878) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 6641611578635998052380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012103) (lf 7379562420672666271798) (lf 15638012103) (lf 15638012103)) (node (lf 132507192090799) (lf 1130538758212337712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11678113926) (lf 918823944650850332) (lf 9076626843361478115376) (lf 11678113926)) (node (lf 9002857885867424759972) (lf 1144008871808172072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 9371900862525073948744) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664330421) (lf 1044913188003184648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038557708) (lf 864790095440904244) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 499755) (lf 7084333445201925619756) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 137997836746760) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 1080976068271767619) (lf 1400875) (lf 1400875)) (node (lf 11806208975238779568176) (lf 8855301942174068244526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108807751488355205487820872) (lf 1130500273425743892) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408175) (lf 828752500919566372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 108861718052886) (lf 13355786375)) (node (lf 7583703085) (lf 7379517370382741323804) (lf 7583703085) (lf 7583703085)) (node (lf 51132727140421) (lf 9150503894947532996662) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856913457) (lf 1130533261996294212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 94568939094056) (lf 9002893914660080746552) (lf 14161207443)) (node (lf 101717107957927) (lf 1080962874132037672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540278906820018198) (lf 9150548943038434689100) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 69826975031351) (lf 7231799291609604079624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 7896026213243641315372) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1130494775330652172) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678910) (lf 78074721468428) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 90673421238059478307651620) (lf 1144030866671910996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1614019) (lf 8855392014166615818286) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 1107982274886811696) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960357789828) (lf 3424633) (lf 8560118002699601379364) (lf 109960357789828)) (node (lf 3691421747) (lf 9150485866255372320796) (lf 3691421747) (lf 3691421747)) (node (lf 112713499443340) (lf 9298059838636526469184) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507124957360) (lf 138005084799056) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 954862087519248530) (lf 138549404860456) (lf 134152767569976) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 1116998268757737512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711868617) (lf 9372081013107238862932) (lf 16711868617) (lf 16711868617)) (node (lf 9372063017957968363734) (lf 7231871349203642138632) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041038983332) (lf 85222084427796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 96766418878476) (lf 3522833) (lf 3522833))) (node (node (lf 130304812884133) (lf 1135043453861691459) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412634141899923931268) (lf 8855256909476329340980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722466349) (lf 11007123492) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375433) (lf 1163344) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p33878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5e38187050b3e482294ac8430f614a3e3fd928f0b7d4a4e0fd847b015d4a46274851ea51b4a342e2528f9086214a946c7f7109d4a2e1088182a513152c36051cd80d647328afc3df22bd4a1e020814124954a16169927290ab1f6c42a85c0a5070f440a952818b22136c20443018b4a017c20c42ff85fe0d54180527f8ada1c9c2ef527d8ada1ca42ef521982aa486293dc6c1050e1b12939c15724e549e62768418a4ef002c0038112a4eb001c08a52738b12014c0c2471f8d0a1c7c382441387c2104a938c44b01010b1e37586ed022d0b0e163834d058549be8a1814aa36301ac8d8526d89d6104a08dc03900f2004405741178236004c08b526b82ba010c0ba46cb864e0c8460646c58d9614f436252698e66149c04c920b0c02078c44987b990ce1ee264ac69b0d3a3252933c5870b8949960e082168997132c28f5263893a1da612f8768a4c30214055525f8d0a1b0a92ec5790d85496e17382e106d149661d882f8a4af154c011525581ae0452929d0e921da195c875515b842e1cd48ad525181ae0402927c085016d1c1e04280ae8e071c0c2a2870688e70eb4239524d914a1f661a487e90fb11f4644087d0a49702140565249826604bc05644ad895a1a3a436c88910d9491e04280b8a48b05840e38022a4870b3c0c25241802a1552438c3d900ae102242ec85d10e148fe1418368a47b012407e523b82be168c2aa52178b4601740c9487780b2485a3e3c8770f8d48e62e19237830648d6327884ea46710c42128d3aa463071411b4dc99ca20a4c6e4522f897e2244411c881104548b62aa873b0d16147a915c4450bb148a62cb85daa44f0c541928c3e877f0e641df487f86e20f023b5c76b10fd0fbe1eb83eea44b1e8c3fbc8870fed488e28e847ea4430b3c573416b82aa05aa3a1c7330e85487e02d807a8d0f1cec343521d87ae157421583eea43707ac1b446878d0e147a90cc2930abe00cc0b65217838a022c05b46bf8d7e1d3205ac0d701f902c605880090169485639c86fb0ec1484e1d08107029548461d2814ca41f0ebc39c86e30ec147961cc91e4a41b1aec3558554a4170df430087468e9f1ce41d787610b3e0e1c3a785e7020511ce0e2826b047911b6236850d08e5456629385fb22b1482639c83af0ec5481e084814909c31384902d1af0f35040e39b874d0e9e1a142b9855481ff03fc00581028107057401e857b056a05ea040c083000e0202901c04907f9480600c8013017147fe2f58456a3fb01a48fe478591021e128fec3e109e6169420d51fb8ade0fea8fcc65f0b06171a8fbc55f02d547d60af82e9032947ce1d9875ea3e316740ca51ef82be16740c951ed8ada176a8f5c28b06d147a614182fa95132a2405b51e7809204028f2c37307852a2600c8114878f0f1c5448099147136966d38da50a3d478e3d28850a3c315f402583fe8fe7210c3f951df8226006405b47a591121e928eec59b23ad1ea606c83688ecf1d9c3d44091826602428edc22104360da28ecc08d017110561f08414a3af0f8420b51cd87c247328ead1a51b15474e24791d18eda1e723a0c7330e81228605c8019022520664508818a39f179c32551cd8b52105a8e5c5a70329472606e8112a38f035c08951c586d21a3438251c38a961b0a8e0c1c5047946fe2d291bd87c2106a8ddc3e10b52106a8dcc62f0cd5205e44d881690b321dc42c51b78d0a1b028dac38d23671cdc3a747ed91121fb28d8c5a9032920ae44d882a8edb1db440c47b7911e1eda419c845106546be3b5882ea35b1fcc42187a6a3570e0c8c551a98f9622043c7475f8e721d7a8d3c7ed111221428d2c1330171468e34d83790e8946868cb919f8bce18a244cc8990cd546763e588811121466e0e282388bc714e438045e18bc214e42f151998a8a152c32551978a7214ec3255195a27222528c9c0930be6462a44cc8991136217a432c76d10c945ae1bd916aa2ff0ddc8bf51918606463e1ae8240a31b05840b183688ee314343bf84910ee2206a8c5c1c5041144f639a863322791eae3d588870fd54626133825b16f5461e22a851ea30b1cdc1c886250ea145863999160a307002405c518180c202e23b9c7730f9e0b5a8bfc7330a561a6c3a2517d90c20f028bdc76d0ef6033a3c6c7df0efb223c3c6476f8ede1df28bcc2a10fbe1f2644787c8a2ef0f8c1f2851ea2eb129c2615173894e13828b8c0a702de082a8b7c2a5227d455e8ab866ea2db099c1e1516b8a5617f43a35169850644fa8b3c37306e22a0289fc1c507120da2446c52b027521868aa87de8ed31ccc1be85fd0cd6217c43087730ed2205c446913ea2cb1dcc41584e0a2c7085c1a382d6a2c314ac3a2515f8af21002328c7a30c9f221c3d540bf8c9e150c32840bd817a004405f515d8fba0efa423c8a5077e1f9e3b887e68f8b1dc43e247658eca211c29b515ba2b61d5a450c8671141456e45087c190ce1f023dec89b0f794566335874722af21848aac88f1119454e02c80b8a28f1cd48a3515184ce453e1cd914d8786452e0a691498fba1e5e44d8796a28f18cc1d48757228b05348a1c8a30f3f21143cf51419136226289fc7470a1a124289ec39d0eae0f0c89dc89911361f7289cc76f0f2544de04a813d226b033c899c78d111e1dda1e3c095012e2e221e2c3c706760f12898c45308f944be18683970789) (ReplayFast.packedGroup 6 0x12b29bbc1cd0aa9134e2698402a6eb150c3135373810e073a91cc59f24714dc68cb9228a6df165c2b586710bb54db62b585daa6d7118490e53698cea48a29b3c56d0b321c6c2ed534380b64d0a9b2c3b306d14a3e2ac8663251d4d8e2ac86630b7d4d8602d9254a6bf16848de52e780a64b9a9aec44101014d0e9a18078a6b7050407f40f181e203829acc55b0e261712940c03125014d5e2b283f0a6ab04240838c50a6a7133c200535186960c0a9a7c5990e46177a9a6c03f00be01ea03ec05d00f94d2e2cc871b25fd41be14480e08b9341bc83f906d034641d22e3c25d227914b62e4852d0b8d457e269915ea693017c20a534788aa02428c8c3b123214d1602d921f2687002c08a53418e4e1352985d1a725a14b96044847723fd4b6e968855d006a21443f683f0a5a315742e15295a52a4aba940c463243949a62ad87130b913f162ba83fe9f833f147e05239a3321bfa7e2c4891f8941be91c9077033e41ba91cc1a7037241aa91bc2252457168c0c9520b8b5210628fbc59b083145663999158a26f0dec89b51df8b1248e28d1c559261545ae2c4923695130df493448a180c2477a44dc0611511223e03088a0910f016403c42e78cb60b9a440c56b25a1219e39592e4909b015c96d484b87b24a02422c15523ed210e399920a8d7f1cdc35f474f8e9e4822420c56f24551d26399874882d305540b4416d82aa05b21f6c3d707d9061e0ab818688130f64204418382ae060a3acc7350eb11d5639a8754907f1ccc8b547e98e66468a3a2c7330e891d1e39987468eaf1cd43ab47a18fd21e823cac7e90f291e263f487888eff1fa43bf481d908a2072413c845104d204e4228812900f21144034787908a1e1a3fdc8430ff520464338810900b219c402477b90ce1dea401c88110051f2e44087ca8faf223c3eb47d5911e1f52406c88f101920de44d88368f9f226c3e744a9910e12a229bc84d0a6d20f642585368a272104289483b9076144a41cc83d0a2520de41b8512903b20fc28947d79072144a254c81d09510d263eb83488fab1f541a4533f8b42104a99ec05b25dd4abe02b92aea42f057c90b44ad8e7612b28ffc3e323fd48660d99218a4070f7c90151fb87be47ea8fac06723e9038609880e08d1f1cec34741cf82c2073a3aec7390eb91d8639c87608ec71ce43b1419382be064a0c8c15f0321115e1f18456828b04bc0a2417d82ba05f20bdc15d02f505de0ae817682f305740bc418f82be063a1fec3df07f9100e1ef84028be31cf42f8474d8e6e1d323a5c7370e9510661f08418851b058c14644b587ca12d20bac15d02e91d4639b8750a2c30dfc8b043ff87be0ffa1fdc3df07f5472e03391ca89e7169427952ad80ce4ab28f7c06323dd48561d99214a3c30f7c8f0420d86ba0d5c17d4207840e0d3c106533b8cae16fa99cc019015548e60d19238a66f16848eb430188820f842758300a66b179c313533380ba01e296cc57525b14cc613c913f04f54cbe02d8078a65b09e413d9169876245a23c9c793069221143eb47db80ba4b023d9c7db0f654c2e0dc930aa5cf069c973532b89ae0462994c45509014c9e16f8368a46f068c0ab91f9042248da992c05900f54c8e03c8009017548e60ab82110cbe48e2990d2350b854c7e01f8447243d4c762cf85e70aa9472e0af82f72395460e8c18078a6370bac3928336a583057c960526d8b4a49b2410c88f10414c663c683bc8e3f169c175871ea62f07ec13d43f187ae0fc2983c72b260d06160ab8184a5cf055c2c492e6a62b0e341b451b182be46c220dc3e108354a2e0ab928aa627133c284441b80d6106a417c4dd0a2620bc440883aa3630ba48d8531180ca46f2987c55d0b06197c2e152c18b4e4b028ddc06b23754c368d39266a61719942e1527980d249e2279c3e100d213cc20c5309826a22261dc815290af222442b42e783b2158c23382e6a60f133428452a98ade133c95447d391361f4c1a4530587a209ea961c59b25854c0e2a185daa6030e2416252ff8d0a1bfa97ec54b0c99110e01d807a882f0f842cd8443082d4bee0af91b090f31b8443c87b2a5f31bc417f51f182be47c297bc383040510061ef8400a5eb00ec03c52f38a761932978c5990bb54bbe01c8078a5db15b42ef52eb869e08da974c03900f54b9e1668184a5b30f7c02292d8a5cb0adc26886c6a5c70adc19c52e185620a9c1b4524382ae490a173c5e50c090b8617082e725394b7e0a08152a4f3166c1f0843f24f147be11191eea5bb151c2a48022a5b70f641699281255e4a5694a87faa5b311ec1ff52d788ee147a961c56f25854b560a0804101594b4e3718554a5a319dc2ed42f585de0bd41b448798fb621e2967c3d104f1212644488490a6d06560af819490e7221c43952cd8b3610ec965c56f0bbd4b260208141010e07a405552c782ae013c921c59324854b162f3862aa58710ec2ec52c185d6065295fc3d7005a0fc295ec5e70c994aee33885970c994ae61648118a5530f7c95452b78efa1e6295ac1cd06d14ace0ab859305a60612958c59b07c210fc20b52a980924aa2957c1570b2a0612956c59d23e94aae1ef856f2553111420052a7841e0302952c141008202d242ac8550f654a8e00380170af2133420052a18282001c009929f899e03f294ec1f703d20da294dc7ed0ff14a6626882b70201)) (q (ReplayFast.packedGroup 6 0x1e5444b8746a9e350448a19212a7e715ac2ee4d61a9e23584a8593f31a2d542ea788d61018e030c69e54f19ac2541c02c8d53018e366a6b0d5071ac2362c02c94f11a59356e08380951ab554261dc8338a577179c95d5507a34a354ca8280c71c81538e1b1835929c554168d28d9aaa071a9c3a65501836e3922a71c23929c535a6013802d1ad1470e8e18628a9ff0cac1604d359a72108469a54fda9fa10bc2188e5aa9fb34f42158d34974b03945d254fba34a3612a7cc54b0c5953de0288408a9eb179c91d54f3833a37baa78c0c51c5d495e09881330aa2495aa77c6b30e994b76098813325b953b61968152a9d7150c31654e9888a1cb42ef54e7945e025c5ba4b839706039c51853f3818635ea706cd9727e6383242dc85b0fe60fbaa72c0b90479538e09980c0a9c30e6c1e054dfa9be11942308d68a9bf35b42338e5aa9bb53740cb81ad1a5153766f581a11a49536ea6d81af034637aaa6dcdf9032e384a9ced39d1089536608481488d7f0e3435f54d78b5201ac9cc54d5856a05daa69c09b0279182630486150aa953461c994b723661a9ca6354cf8e7a17ac28f54cd82c2057c11b54cb839608f2a64c3df07c611f2a63c6130c0e1552a62c6ad0d7a1552a60c1c12981530e2a285390d8d530612483a70c76456aa5fc57922be10040f2c0a5028907860f2833f03c144561bd8095027944268848f4108464452a5ec41f085a3c72a5dc6b3296d52e62f48456a96f0e4c3a654b5a7b2147a838cef5211606a483854b380ca13d2a58c3b5047f1bac3b0423b847e0d5c11d54438c8a52aa106c20d0471507e3aa941f288552be24a9478a8870c6ca2154ad8fce144aa55c3b50ec5508e4169155284552a689d8754a94f1a6c34e8cbca94b169c0c854a38382092454454a189660382a4fc38723655276279920b05f551dea3b8890a9370ea43ab54998aee05e23e2c2170f8a1242a20c0e328814fb63a691b30ae64fb431554978a4e1d1aa4ac7350db209fc9268754a9271a2c25a549181d240caa47c715283e1d52a46d26f0eb11f0e3e18216a917019c0c754898aee05daa43c6ed0ec1521639a873319a51f0e3cf87c2a90302042dd9480a90715ec2bb8750a90301cc7a64843872646ca14fc5271085074e1a381d3053d51fe34f919ca8fb1144237547b8d6a1d32962c573258951e61ce8633113151de41184c2a8eb062492c460b8c2e182c2aa5473873a1d52a38c897284551be1bc869f0e89514e1c883b323661d843b1860f28a550de1c89436a8db0ea4a26546b8c6a1d5aa34c2830581519e3b68490a8cb1acca2e54638aea1002a09c5230e2a504c3a2546190c21d1aa2fc515090151761c8874ca33b0de48ce8744a8b70e8408686db28b3053c16b94578fa21e6aa2ac5a30321514e2cf8102a8a3066c84b544f8f2a20a2442c7e7110951363198756a8971b5c3aa54498406511e2bb817aa88b16ec132866ea8871a7438a54418d220b02a1fc355058150f62288490a877018c011515989424562a1cc6990d363052a1bc61b2365508636c94110d32508244cc8990ead50d68e88490a8670ea48a28754a8631694209542f8c761d5aa16c6d90dbe3402a15c0e5027546768ce82a0a8531d5c40c8490a84f0d7410254258a461a643a254238d32458297ed2970b3e4bf2a10c715283f1dac44f541d904612fa09fc09b027d1326264851ea8371b7c3aa541982160b5aa08c3a30db21d5209fc3e9027e50442365417a82211aa09fc3750a42026c075813ea82b165c2ee47c58f8a206aa09c76b112150464088790906720cc451481390262252a07c57b02ed503622b851e8f071df43c1540b89a21b12a04c04702e9501e08286cd05f9501619685e0a8071db424754018ae205da9ffc06908294ff63bd879ca7f700f40bc53f98b2a060a98ac6c70d820a0c98a53f7a7ae0da29fac06102294fce11980c0a7e3019499b5357897a4d5a9c2c06327094fbe147816ca7db152c36353eb8a8a4bf29f4c04302f14f9e2b89228a7cb1f741e153d38afa4f4a9e4c04727914f8e344828ca73315f40259398a7c3064c8b48194a7bf011c2bd82bb02f54f7602283fca6a710e49a953db8afa012c20153d9811247fa9ebc5ed039d4f5615a817aa7a7012c20053d189ca147a9e6c55d27994f3e2679202a2bf01248af53cd87e20fbc29084a708de4a2e40888388b1f163c94553cb828249829e4c571278f0acc0bd53c1852a4f029e2c06923b94f0e2b483eea783159c0b653bf88a617c29dec59b0bb94eee14182fca77301948ee53b78b52064a0fec2af03f94ed633484250b854ece2ef85970cf94ec61f791a70b85487e225803d243d4ebe02982cd03094eb6411883aa75715ec0bd53a9806e10840b691e324cd4e369c68850a74f0a0c1d882fca74b14e48eb53a3807a01fa9d0c38923154e7e2b88178a73b1e9442885c283fb07f40ba539b8ad205ac8d683f0a73306540c9817b22d205e29cbc57d02f54e561ab8208a72715f40bc539183e605e220bc05f082d4e3e01e8174a71b1e940b6538b841609ca9c4c03d00f14e1e00c8100a57316240d48182a54f193c95392af00324ae2953c59500ae193c9538182a61b15749869280a70b08cc915530ba6164a029c1c8510fda125c90e538187560f4a9bfc0d723cd4df614182bca6f7169c0c953798516) (q (ReplayFast.packedGroup 6 0x4bc09980ab015a074422c87ab00b23f1c2af85dd1b251eae0978133015a116405581d11afe1574a7d85dd806e38aa014c0290bba112c6a745dd9d2a15ac3d58e5b0f563a542b594151ac23454003812f026617740e880aa8bbb3a5468a8007005215ac3d585dd009a351c96c80591c9235a474a812f026602ac1008d569ad3147428c8da49aaf36146c98d390f46193c2c78d869a8f00a46a74d39806e15a40b54d15805234522eecd2d1a72541c01c92dd0bb934e602c8d8a8f573a540148d392a0e1eac01c8d4e9a2b541c9748d149a733a5400387ab1ac1345669c8d3d0912351a3d5c12f026602ac028c61d015900a674a802900a2107471992d91ac101466b0805100ca491a028c029083a3a5496c8e81085a364a014c0291ce2358402892470f563902028ce4100ca1eaa014cd1500a2009c0148d9b1ad24aa46ab4d9b9d2a3834028802b005a366c6f78df69b373a54706812f02663602028c0511ac239046cd87ab1c1f018c9234d9b86c60d6411c80bd0f5501466b08e411d2a34542b585e70ce239d43138629040239ec74a85970ce2179c326820f00a208cc3d5c0c91b35014674a845900a239240648e0f2a764fe43d593c29cf703248444e759d2a3584706812f026602b431280aa9cd7005c9204e5b8b3a1772715c3ef235a05aa706c0071a2a0d8c1ac8e2b0b3a383472d823d0325396e00392472a0d383668a8e2b0b3a001ca838e950ad6179c3388e0c9c5738ac00395071d2a34542b58e5b000e538c6c34e3986b21d8a715ce2b000e541c74a8d150ad638e472dc5e70ce2165c706ce0d0bce003400783512a02192a71cc17f000e538ca894e339c66108c2168e6a9c67395c2138e5a9c57001c9588d149c1b189c05386289a2b01bc74a8d611a2a107496c94fd1c19194632888449c4f057402180229a2b3454706ce33019239d26f7c47b249135fe8d28d929a2b35fc68a8def00ca366a6f7cd7f2a09365e02791de9aff35fc00380c923a935fe6bf8d611b2e3a540978133019202ac6f791ad1c4d365e9248d609aff358474a80c9273934566b08d151c5635fc012802d019254f474a4d7f9c923a5409781331afe032405680ab1b2e074410087f51cf642226cbc45929ba54ea6c0c201015535fe74a80070082360471c84591afe1fb4a6e80c92a7536060218041000e39240e88d7f0f4a2114a7d4d7f9c1a04c43fc8d970b0e102426b91a5022a35fc08e8d809b2f46946cb4e0d826601440278e0c9c7304bc0584e2f81d205b2715ce391c55389e22c847b1c5e48747134def9c923a540e88201108a37ba9cec12f026654e271cce95025e04cca9c8e491d2a04bc0998e39015a02ac22c847b1c5e07441008e27243a37bc3fa8e7b8ece211271cc0451c4e161c7248e2f270612749684d159ac23454a8d8e389a2b03247358e7b0b0e392474a812f0cbe3454a9d924901620094022804303a237dc2af939c9a2b161c02880931c9200b4987855d10a2213c3f687f707de102422c848b24924f3400392471a2954f6924953b88f6396aa9cc025005a00ac7138def08f60804059550182060d643b054dd8aba0fba711d4dd037a06ec71154ddaa0238ca6c7cd8f1ac24bc602192f09b1f363c6a78dff035a3902701d4dd1c0637bc0cd8d2c9c933a540398e48a607012ca984e499b1e353a709c1f5280137ce6f98e131c9137ce698953b1a8103066c7851d06a20d7c9418df30aee54c40fa80470086012c0bb847f05824c0c70380c12a714c0e33b95330e4e4c0a703ce071a8234a40d38d30aa7337cca9880431b1e346a6f9cd8f1a9e4a0c72981b11bfd34966f98d251a52066469854db825e04cca6d529f80924a7a6fccdf92a7e3502703d53d2a8137ce6f981b1034a37aa6f9ce07033637ca724ce49036a37ca709c1bd2a7137e6aa18e13033637e2aa1c1a9036a37aaaa0ce490352381aa9fcd29033a3492a9ec1bd034a384aa9dc1b3037a3492a9ccd41036237e2a8fc6770b3a4fcaa6dc1fb01554bc62bb820102f1363e6c7805b026204546dac4fb0101363ea6d8d8f007649c49784d8fa4e2536ca9c953b1b6a547c6c74db5807a06cc6e7811f1b6954ee6ee8dc5023e3922a9cd4db25e354e472492f12a6e37e40cc93331c254bc6a6d8e4925e238cc0cf8e12aa73536ca9c92f12a76380c0d38e22aa7706e40d18e06a5e301749785539a9b654dca9c81b3033a4ccc70355399be6069c9998deaa5e34bbca8347238e464bc2a9bc03d2a6154ce33b856b0c554ef633b856b2779536ea6d8039000e543c1e89506a9e704c4099854d0a9e008aa6dd4db250704bc94154dbaa6601e402e927129b638cca798e02aa6715dca98953302f15446a888d8aaa6b167c326553384023582a98c1f529314f562bd93d4aa5f19440b5552d86c60d440978133015a02c40218204aa5713343635529826204cc0af806b0045549e11580bcaa4b14740978133016202ac022847c8183088c0605273835249caa91c5590352170a060c13300c60302a90c5bf234e4a02a8fc05923495476295837f0e8d546e71784891c55546608686df1bc5545e9089515a2920f029dbc06b276d354e29587469a37346c6a980c51b35544e28e85191b3636942448d96aa23367c0d18d86a53f04c4097929eaa1f04bc0a9550daa1a380c0dd8e12aa1b06840d48e32aa17) (ReplayFast.packedGroup 6 0x589c69981b91a85589e6978e25037a38d2af6d5ed1e1558962f288590c09588e75a8ebb03663afab10cec7200a06f47f8561f8b321c02b0ec37f111a51c63ca94708cdb16e4336561b896a147ab0cc2dd2266032ab0bc3a9283604349375615874a57dab09d0fb2c23582c0d381a51e99583e1558368ac1b1f3c3c5560ba1523c2c0d89072a647016499156098c5e1d8ab03c0d10cda58163bf8868ac070eb41e95143a33618bc8a152b182e24ac2b00d455294a1d7aaffc05d26f557f611e82370b4601740ca55fb802202b2afcc41d0b8957de31a9143829a450ca4d55f58f9e1e02af9d277265d53fe30b94feabe3041c16b55ef8c5e085aaf6cef9033a3d32aeec0731e5556f614195bd22d21cecaee55eb872e0c341e055e9850a0afaaf3c3730e89579637d875eabc71f741e255e18c364b4aaefd319026d5776141916907621cf4aa255db867e0ef2aecc49d2481575e406955eab4b569473d55d5a56e39eaae9d1770205574695b814ca26b025c89a55cf893a033aae6c6192365572e30e8204ab930dc473d55c78f2e556aaaed55d1149501ea8d9407029557160b1958c9ceb09b40e283b50c8a39d4ac285a7233550ee1ce943aab87119c86c55c18e8e465416e55bf8e7a07241b455bd871205c435b82bea877222c44b943b2ab945ee8bd879c8edf1dbc3dd55bbab4e0ef23e9c27d0fa556e60988285227d56d6295837f2b6a04eaa09c6992825204e14f88132ac1079607981e4ab6f18542bf55b5a32a4582ad9c7b90f2156c630e8678ab5f0e2430b8171041552d605494b4ab5b1b0416055ab8f7a1e2aad4c0ed01e6008aad3d149028d56963c683c2ab4745241e155a187360c94a8a933a87e70fcc24255618a4e1804ab05321894e4c82acfc2771fc14bce29c92f2ab3b042c094559b81260b72accc35d069e0d8c9bb5597893a0342acac2870d1d564e15f82c12b23011c0bc558f8f0e1f92ac6c2850045562e35b872eab130e2489f918d050e15523e1d211074a1f0aa13c05d284d542e1be852b2a16552aac3c78502551bd637c86f4ab0b08e4abf823c839f114c22a81ceab07072c12055258a3a54942405377a31a4ddc1b4558180864e7aabfc063032955f603980d09513096c544557b8bae19faabcc28706d155de29e85390e0955ae1c4956aaaeb54549095573a2920ef2ab8c045080555be3458554aadb01740c7516f838a0e24014916f040555ae1029569854a0da2ab3c0f7028955963248554aac709448f246f58dea1552ab0c0992abf125ca3e553f8c0254fa9dfc1c9277d55763f383c0aab70e6c0a655598efa39eaaabc38f01520822544c373053e2a2444b83430fce0f0a9c8c04327215556086814aa2af17ec2509157292d554e28a847caaa30e2407b954f81520512a4bc5fb292d55361309546aa9714ac88a457f87ea15faaa4c83f0a56465488a554786420f12aa2c5552a82062c17d46958d2a2122aa1c2070416071413c55418dce1bbc2aa553f8132078aa91c7bd0fb953fe1c4826d02e2071410254e98c7e190c2aa54d58b12548a0e9c37503a54ea62b493a8a61b109498653b58b0e4ed2985c42b261552fe35c94fea8d715e4a5f4def874e51aa6b4c5831bdd355e2ad8d688acf159c6ab4d7f8ade53a269acd7f1a6950ae1bb942aa73700dc9cd5293808a4a4a254c3dd0951534e1bd94d2a8370e8ca0d52d3871a4b4a16ec37f05b94f0e01b93c2a7f3015c9fc546f8af653529abc52328dd4d4e01a9356a4db01249a941fd808607f2706c3e124d922062ce88809097015442542ad855a3832269c57909a554a61f09528a727012c9c9520b80d6482a98ec3af24124c743b054d38a52534aa9ec5292632534aa9dd1e125b2080aa9cc0f5028953fe14180f729fd546e1d48754a8830dfc295877d22aa04eca209160aa0b148c073837f0275540637386ef0c1152a61ce86d729524f32a7ec3b30ec153ee1b7825b077952fea5f83faa9c7149488a543b8f2e45040a582d10ea939ee2948e7aa84f016411d53cd864a0f128b1c3a1062a041c0a3879d0f361f043e8916289c313840a5539d829a4ff4068533b8212052a89bc25f226d4c8622885210a254b4e35a8750a57308e411e808528754ac61c49427057d38ce1b9942485bb14ac09e421984320ebc1da8bb9049e2bd210cc3af076a2ee4908879b0fa21e743e083b3072a2bd47198219042618bc3ae83af068e1b341d98c3f072a041c16e52498c6e4022920c0cf0eea47563cb814c899701242659462a35b18948d94e7b812e04f273ac3b50c8a1d7a72dc6e925a5395e1a38397077a0b2e16582129c672ee40c08c3e9c5711d428f42db8ae653d216cc2db06820b62713c3b50179383606c93e29bef013c95c44d38092134a6f7c559267536962cc87210bbd367e6cf8da5037606a47e44da59fb606847e74d9f9d6e3ae40d18ebe9b373adc0cb8eb49b273ef47e4819b1d71362e566825115fd361e09881331c4d361627587029b0316843254d7f885210bc72b4d698b0a1c342e24d57853605b26a3c4bd05362b6a68ad2a323ad1eae99081828bbb15a42ee40299a8e00a402f84410f5500a66a380290f5601646d647aba5d2541a014c0291a8e111c68a87ab1aae46946cf4d5780b2367a68ac0070072541a3d5c7ab1d2a04bc0998d811ac11eae6b0841d1c92)))) (q (q (ReplayFast.packedGroup 6 0x5ec6735801d016d5ebe7e58fbf033a3fa2bd6c6210d621d42a07d40f29121d2abd5c68d0519516613f83a128b15ea68a583bcaa9f0e3caa757a7874a4e72a9cc38f014654e2b30c0972cc239ea8e4c06723915e961d3814d0f3e228ca1756d187465b42bd1c3a702995e868e89754af3f4bd401d801302015a8eb51814aaf3b1bc408a579b870e5d5e1d59756af330e1ca7742a186da0a82bcbc04704055e56169814aaf2707ec13b579186e61d1abc7c4b10a3d48b62d2922caf1b03a48ba578ba4261b64bc4c79b0fa257c2bc3c1c106ea1f52bc2c61d2aad57c613f830b2be15e0e31d97548edf1dbc0f1538780124e1abc0c0a302895dfe0849056ad331e643ce87d50f8209f4b4c8212aefb465c99a51ad872246b2aead5d50299540e1c89502aef70c1cab954cd80360054a66577987220da2bbbc5790d8d5dd610185e72ee715dc31351a986ee46a4b8c5771a56e4842bb7c01b002a02dab5fc34704fa5afc109576d86160b5abb5c5f3040d5c561bf9714ae4f09ac1c19726aed30ea4aba576785160bea757ceaf1e323dfc06290ca9d5f5d9c06380c91d5d5d9e7c980c31e8d5d96133913ca05b3d1c816811d20c55d8e2a4854f0c955d8600c80acaebf1a7c29180e923395d3e1b6974eaebb0944ad2c3712b495d6e1bc9496aeb30c643c6942aaeaf0cb41e9575588a2125c24851a981d646a2ba9c28905f95d46b9487dcae9f0e74ba6c31b07815d063cb9740ae9714a4aaf57498be6527aba3c3870e9957961d995e4ae8b166c2aa57438d661d2a3c9c793026d5d063ee94faad775aec3c7488d86fe2232045c23101155cfeb8f971ca38715cc8e1573d87360ef2b9dc6910e5d5cae2bb972aae73062411b573785da08dab9ac1c523165cce102973180865cbe2b8817aae5b06d485d572b807a05eab94c7972de55c9e8c997258f325bcab91c2592cf55c862b685db0a8a1b0ab8fc795112e45fab8ec52b28555c6e2ce957eae330ddc29280eb027551fe29580eb28fd5c5e1cb83c0a3270dfc295877d22aa464ab8ad64f232a525aaaac3a12aa9464e16e91930e8d5c4e0da90faa72f012c9cb488d8efa4554446829722c151660869458ac0709bcb0157118ada1b0a8d4d1a905415c3e005801300f158b6295837f2c5a0b729d5c04327555c3600d800d01595c2e021804105795a6eb4d87dcae130dbc0ef55658c8e5592b83c5e70b46192ab82c55f02d95c0e1b781e2ae03041c82356ffa48e019402c844cadfb001c07e56fb8ed61e6ab5bc1412d6d5be60088007015d5bde00e800f01555bd61d4814aade70ea40a656f1adae00f415e56ef8a8a176aac1c5470b3e560c01156ed834e3c2ab75c1cb013e4d1ab74c0af02895b9e2b8856d05855b9624e966aadc74ff40a3454b8a96150c38256e18f0a1e6ab6fc5730c5105ce079817305855b76033823aadb705840af8238adb30624a3a80610475515e85e907503b63df216ad45705a94516a4d83a92289383e11e8e0f0471533605c94ccadaf0af4b5a8178adab016492356d38aee18a2b68c6df0eb11ade14186b70d52551295ac73d256908b61169258913318cc24e8898ad9f150c31456cd875a0e041e955798e7655e2b65c23d046e51ee2d18194a7af0e34a3d408b81164f5ab64d2ef0072004405556c78d261d920f2c38b03c95b1697a92ef02895b0e34285e30d81506636d9418ad830dbc1e156bf82fe0be2270c4a702121382b5ec79b2d771e1409456b98d0e1b02b5bd6b527d20af2a03c3a90f2e4504a0354878766521ab5ac2bd0af60b02b59c3a70c761f1624b84510f895ac60e09682ac4701ccb1156af8f2e5362b56c79f06915aae1a4879f02995aa615f85772b255a9e1be9424ad4b0c4409556a38f361e1409256a191461d62b4fc0cb2d3b5a043ba569ba282546ab4cc17f05f55a5e1ce83c2ad2b01840895693864e01cc09656918a3611f2b47c71320095a3643083c2a49f493c0039260ad17149407384c6ad131e3cb43c785024d5876073961cad0b0c9c09556838c6e1f0ab40c3a523a959fe1d783d285971e643ce87d50f820b2ab3ec1b3212d58b63ca962cacf70254b0c56798ae615b433c56779dfa3bb40d98f04aceb031475d56738f160e9c8ea5671892e033a3c6c78d078159be36d9667894e1382b30d13301a51e0e3c1812cabf71494b335451a5de00e4afd5077acc241dca288f12acc359840d481b520d559b699792ef00ba0c0ab35c3a1273959a629283712ccf039c09d44bb89761f5ab32c05900ba08da15dc389057608040a2562f80e658bab31cf19213e066c83e562b87120a94b1556619dde067477d565f81ce45d2b2ec3ad04d60f4ab2dc5470a9a192ab2cd2f50076004c07e565780e63c5ab2ac59d0bb5594e04b8138aca3148c3a0564f86fe39eab26c1b703760684851564b8dae50cab24c37f111956560838fb88dcb12c437286a92b2949be1d4926f2935591e7a681af1df159162f9916eac87354472181bb1d1d59063cb81469c47388c6a08d2d037234c2b1fc4211e71450e1d49142ac7b01cc7858f1903463d32b1dc28305f158e60838fa8ac6f051cac3d5870f3558d678c901ba03604748235633820e04ac3c096318f2e484aae0c37f0a565702b17c24f03023beab16c8970e9158ae0f7836880a301441014f5b9d723d6c0628fd8ac53) (ReplayFast.packedGroup 6 0x352c38686830d4a21ac436876510a217942e0989f9a8a068c9818d2ea747627421793a300ca627a9d1d89d085e10749d18d50b13f017c68e589d9d1e626e0ae85712e8962668e68302b0db1cec39c85a530d9625e016936ab0471cf439d83e130451a5642b86950c05623e277988eb12b17dc0018848b1276194c48d1a7257d623e39d87390b4e0bdc384588d8e761ce470e53598b0e4d6472a4e1d8b4e1bfa6ddc42f2f7a386cc458e1d1aae21443f692bf096e36eac45c73b0e721c94c444dbba6a636ec15980ff0282030c6af58858e761cdcc4258898b4a13ac37f52bf8aba10bc95f458f9c62163c73e8e6d27e23672c43c55b1cfd5ef639d8737056a1cacbde5885856a5ef2c41c5770d01620671a80c91ced61fe0618e34b0df19ccc37587d8e761ce437f870109ae0b2494a587ba4024fd2c3cd22718aa0c3463e58778dae3a9294ad2950dd95d1639e873b07c25d12c3ac04303e61c1a72cc73d0a360d9c7328e5907c248b2c39c7370e161c3472884cd2fa9119e23383eeb0e304846f0586f8e7a1cdc0fa96d2b0db13ac384586b8ab2195c2e058699ce64c3e73484231aa149a626886c0a3f30c3465051a39caa1c447524e4f89da4ffa704c73d0e7216843294d818e7a1cec0ae83df0afa15522e2c73d0e7217147048e450b124c3c9688e4f0caa36022e2c3e10e7a146c39d836702ba468c91685550b0216842e28e611cca1c448fc45c58aba4c3c2e287111d35468e2bb857b2346162470b8e1b0cca49a28d1d1a326b23a4ac33c32f2c0561962ae842124cd618e2c485c48f5716243d557cb87360db41de97cb0fb95a861d392110c761e7cb50573786ba5cdac30c0e72d7657eac2fc61d0cf961761879716b0b70ebc3b05859820e484c18596bcb0af0ce417e53ab856a4eaaadfc389227e56fc326560bac1606940cc8ef8b0ab0a4c14a9032b0a7066484f5851883a0202c27c449010121c60f9939290b707ccac046ed8b2a21c2173c4670062216c17346eb8dd61bc43768cc68dd731443758c58aabb0c84577407d807601f2a39d55d28e561360cc8f02b09706dc0d89078832701740c956fd80265bf2c24c0751615611e1c38750a56f592495b814ab08b50ac95b933ab0875d441e2584184ba5b02189c5bb06261c62c1fd5e70e1e0f02c1ec37304ba17f4a3096c0b0771864ba15839870e5732c1bc3b50ebd60d62cd8412ae9b0ea4a25524d86da5d326f7c735038249346f75477a6ae1a7ca3b56538a52594aab3c3712acd5eb61c897aca85f0e9ca1754bf871652fa2b3c0330acd5b6e1b180290be60d4410452a780c24a9a95cd6db257152561d19494a93b01a4a4e541f873a507ac17c371305d4ac62b692b0b04f13b4c13580587c2057cc02474586fa1d12c19c1b9036e06ac779583186960bf2ab3c37b2acd60be3c6813ca12b3c440cd9094b05b133c23e5195a32a0a7ac15c39b267560a6033925490ff0e6c43f4ea78192031c753582780d21062c12c011000e02aac11c5a90aa9608602283feaae311ecab8581f9e36108478e581d86aa0d2c15f581b8032002c057581981b603f2c0bc197035a3c0ac07c15d301d605622683df07ea1552b14d0772ad238d469781a91c09589eb149626b0275c2c930556786fe2dc2257c38b2acd03c625780f0b0234f4cb26c1f3090958a6b1481b70376392a84bd64d212d603e0b08204ad2f0dccb4b580d8aee18b2c05d3d3090960262f98028a9bb4b448d394dcb00f09445a158058b521822c01d1e107f6480c2bc82c2b0033c440d29094a51315cc944862cafff564c2a286c0affb15b42b882beaff715bc20057f98db21b7c64d4827904e1f92bfbceab1e1a031c78f553d86f6095ca9e57f591be096c47357f386fe504ab26d64d2fe6068c0dc8efcafe75934782819f1e41586e07e96d6850b0a14b0d54f98a7a53e2b0dc361050e586abf8c25b04a2241a078c28501e15fbe2bb93faa9d714e4a7557ed87360f0abf5d7eb04c2093c5dc57eb958a094457a55c3ab8643aaa6fd4df1d295fa62ba83faaae315d4ab857e786aa0d2c16257e586e60f02b3bc05f2745584e1cd914aaad30abcab453658e720a0c9b25611ac265844bf2819d036a59dabf2cef1035241b2bf1c5790d815f862c185c2afbf0d741a782c4a12f5f7c8499097037a3beabefd7df1e26069c78657df8352069485d55e38f2e578abeec571269d5f6e03080632c755f661b7837312415f3e1248bbc967f5f3c59f57d7871604bcac6d18d2b1a0da259fcb3f049e09245574b3f967e096456157d58a8a14e4360568d86e65a34af357d39c660dcc8be57d185821a14ad6d6b52b595f3e12d825104c22aa2be6c5ad0cf55f2e1d29640af2b0e74423944aa58b52dc9628842aed74e4ca44926b09095d26ba48e488eb30ea408387589aa70dfc3be915505ba354c049976aa3530424b5e933a8f7f1a748d4475985aa484a10ac63504fe0e8c39a824b2f0e070444e87990f7e1d64bca8214af930da416f8236af8f1db4baa57c582123b72ac3d58729b15f0e09795d2ab0f0424ac3578987425e228cfc56b233d5f0618a812aaf7f0dcc8a857bd8af61b0abddd0f31f1a031479557b1aede5ec42aa57b98032002cb7453f780320a249fb57b78cc6432abdac69f01d63b628c1c05923055ece0048007017155be8bb956f0a3d)) (q (ReplayFast.packedGroup 6 0x23be71083eb1c86068c6a1870b07d600140d1819f1c96020c7318e891c62371c67f8e8a91d736846c681a31b11215e2448e9c8dbb1cf439b97728d9f1cf439b857703ea18b22fac03d110d0fae1f58e6888cf119c47c8857165d119e2eb85cd11fa15521f5c86f07b2001439e873b0e6e1ce40ae83eb006a23ac2b184670ae23a0c2308b05163623bc4768b1d07de15543f585810b9e165c2cc85cd16322c5c32c85f51d361b3c3b2446791d60fac01a80e310de001439b851708ce15ec26a86dd0b0e359c73f84bd16462c4c2fd92da9acf4dac8d38e1a8dbb39dc7448461097a2c4a233c8eb0ac60fac01a886f07b2001439e873b0e6e1ce40ae84671ace39dc2308b1b11de23b458e83ef162e17d42aa87eb0cb216043278e870eca48ec2cf8e151d161b749574d6788ce23ac4378e8308c2198c58b446791d617cc1f58035000a1954747846727221a02233c5630b0e170c42887ed26d6119c6b748eb9d060fac43780051af236946f08de51aee12f458388f51cfa3a146b988eb0086359a73ec73d0e761cdc0ae92f10aee35c42aa85cd0c4d379607183530126118c0a28b1301ce28626f0c86f1af236941f585871bc2118c9858b130cd2197425e8e3d1d3261bc7494de187d621bc6bc8da50b0e00146bb84bd1626128496d4da58e761cdc2bd86c10e161c9c747930d1ca23a5a6bcc3eb01c621bc002851709aa15ec6d2800509ee35e42808503161935e638580051af237842808b089bc31ce436b8501162135e62bd873d0e6e3784978862d03ea37946bc80c71c7d379639d873926961bfc2cf84891d0d378639c8e85269644b26d2c4b70e7a1cdc2c392db0caa189c74b43eb90de00141f58e831b4a118c2808b049b4b3a0c6e693df07d612dc43780051b4a37946f0846107da1fb44288e8f1c37161c33192d09bc34f7c6d28de5096e00146f08e63056615dca048d731d0a07cc71b93b510a21fb424b83ec9bc34f7c6bb8da5096e378428080809bc337847268d451d0a1c4cc494de1800a4bc468c8de11ae135de74992f11aed37962ae85651d11369602384051c36359c9e48571000a0d6c39c83610a2e112c90f8b111b4a13d417e8b0915ce042436f8de49c3715c4002873d0e761ce40ae8461160a23bc58e850509f2155458c8b150b3261da6f0d89126b1046e0f9811a87d70fac74144678062119a1f5cdcd1c36118423183eb1bc223ac728d2f11af923ae2b880050e7a1cec0ae88eb0aaa165c2448e9091d7112c4754de1808e359e2b88d6725e24e446a280c91c6d359e68c8d732a6203246b143eb88c611849ef80051ca239f458383eb010237846b38d771ae21c4c9c198649bc34bc47268d4502424a946f04e7d808e10142268e7d2e1e03f273ec463008e01e402c81411aa939469ef8405000a1cdc73182b30aee3a4c728922c9c3737344378405000a2c145898e1b2792394673e844c9c3721bc39b8b1b000a2c1470d86990a0e2c6270dcdcd10de1cdc58d8523000a4f7c39e87311c363a242c38e511d264bc42bb86271aee19549854e518aba161c33185c310a2213c3f687f726d600042438409094e4eb48ba4e1b9ca223bc39e873b06b60d840ae85710aaa16742cc82fb1c363a7c1678ae8a467068471a4cff9cba15949638e1500ae16540ab83d90e6e1ce428b80e3097a4d4c26a87eb0c9e1fdc91986ed0b3e135c74387030592061c31d863919fa5b1c67f52c78e761ce42d382eb0e0148ce39d87390dfe1c0426b82eb0dda3852737ce6f0b8548b65878b070d3e2b5a73ec03d05665c3c08046a18aba1a0c38685bf10a21fb443692bf07e20fb435098951a8939e69c28db09cdf3544736c1a91c41398e02393c69c633a3c3868ea29c23069496349059c42068472148578b9e1552002c41d30a200148f08904800b6144002841d10ae4f4cc34486f8a3621ae23f92f108f9215ec28800530d221ac954885690d7215c2b8841d10de17842ef859710d64bc4ac081f30cf92416002986890d7146c435939308fd21be42b851710de4e5c9a0486f86a60d8435c872d058121ae28d861d0901215e42b9851000a350c73784271ced215e0029851246634fc2148e6c8a6b163c8f04005883a14d4b3b80048caf0d941a9817502f615dc10445b7b13662022c7c51b260621c42404535b13a4e8c20e84310a6a16dc2c781a90cae4734705465782ba15f4c118e108b6f1c2c2da8d810b6e1c443869873310a3a8a2dbc3e102ba1cf428d83670afa48b475245b58e161cec39c85b3311239922d9c70b0e221c3472298851cc5163e0ae8e690afa3604c1185a11c2239f46c085810b1e1704c35865f1c624c0c74b458f809e478422c939303a2214442788570c9e163c2f286570c09163e2028e792606163a29ad3a3083a39a49e984cd310d14ce1678af0800b4e8cc4d841d1a8634dc9c9939723c24f4c00285b70ab2156c2d985b51a8a352c30e86b9165d00169d18d371b0216846a483e102ba1cf428d83670afa48b46a698231a5610749e984b723c211642c09397051e4e4c0e8989b1a861ce4c5085330a6a34fc32e84cd1a961c34352886b10de21b4327885910a21814c4f8005030a170436c8904b14305749d18d370afa608c6958d810b4235241f0873d0a360d9c9168d4d3136350c69f8157083a4f4c25b8d810b024e5c147865d099a) (q (ReplayFast.packedGroup 6 0x1a021f5c00102ae10e4173ce9d091239ca0abc06f0be600046c093970afa00141b2851b06ce0d4c1ad836102ba47849e98535305a13341608157313616dcc1185a10cf6198c06496291615055e00093d30a3617cc8f0982d0a6a055c0648dbf023a374a0abc0010a6a055c0648e2d091238ea0abc0010a3617cc8f093930902028429a8d810107165c340918111dd000e03180b8800300140ae8e83000217dcc4d800301064edc2d4806b304615ec0ab9237044646f42758da11b2a625c3f688511b52369c6d5870d1ad1055e2fb808325f601ac2d4989b00020d6c1b08157239a46f427684eb09f2377c17e811d1b8e011c159935b0cad055e0ae85f70106608c2bd855725f6000cc4d800100de3a0c002866302ae625c3f68851019238f4173962705d638fc2c2870d0b7d0b9e2968d570e2638fcc458e2482af3a0c00080c91c51020e00185f73136000474180050106046c331855902ae38a4705804f11ba477c1078e091cc1055e7418003000a00042fb989b0106046c33198970fda2144a6a8e05037636ec2e2411b819238d2041c5f731363a3c00180011d0621bc00286630106382c2c481a9009e5354427864f030a046c2328d6b30ea365208dc2c90bee21bc0028739160a2c74c3685b51cca2c6436f84ff1629020e002800100063a0c33198970fda2144a6a8e2080070004741886f0006020c72f84631ae6032447c8e368107000c2fb989b07c20004741886f000a1cec0ae92f10aee1b3c36e83eb0c16608c2d0808308c635c46ba8d631abe15746cb408382ba17dc2bb982310de1b3cc4d80010106001472e811b1cb238a470585b3009e45aa001c5f710de0d941ad815d02ae397c08d85770d9e18bcc118e29000608e47058211158d055e0ab85f731360f84000886f05ce3a14367987f1cf90b9e000802d0bee3a0c43780050e72157490e87eb0fda193c42883ed163a14bc36e82e70caa5f82297c55d07da17dc00080050a5e385c2c4804f30c6061416486d930da44b2297c55d07da17dc000800502ba608c2bd8e931aae44b4c45988f30e239321f6c5f700023a0c4378005000606f40d486cf1c9a385cbde988b00d648dc749912d1d221614386865d0b7d055e2fb989b000221bc0028b0500061b3c74281a9239a385a001c0030bee626c000815d1c6a38dc0d4857730463812001c5f731360f84000886f0e7605740dd81a11d0a385436e83eb0b52182a000c0830002626c73940018bee3a0c437815d0002000c4768d451a6e4bc42bb86cf0dba0b9c68c98231a5e19542c181571a550b9e1f08e8310de1cf439d815d25e215dc36786dd3046155432a85810b4235d471d8e1902af068c985411b87c21cf439d815d1cbe39842bb85a10aa9000e00083e11d0621bc002873d06ca1cec1ad815d1d0a39746a192f10aee1b3c6b898230aaa38d42318e150b423a1c11c821108822f12000c8ed02ae17cc1f08e8310de001439e873b02ba350c6a48d370ab2198c2d083d708c215542bd8d4b05ce14bc68c860326c6214442787ed10da21cc9b5935307da000c0008d210d2a14c43028d2b0c9634bc0f9926b051e0acc3518d33034e046a325c1a30f56083c70446058b424bec03582c9237a135c27586e11a99180e6a185890b0a34ac6a6806b246e4b04b138681162d14be23086630ab24a043f787ed10b221442df852f0b12181469581d900d648dc69742e78e1a1c4c6a6988b1a65055e74180050bca19644768d431a6e15642c1846105ce34bc3258d1926164a043f587ef0fda2164428860326c634740ab8d2b04464eda0abcd3707ae055c0d387651a661a4cbde8d4a8c9721bcc3a8d1c85cf3a0c4768d3708c20f5c6a185830ab2196431785f307c221bc002836506b61cdc1b085170486192c173867b17ae346458b8ce711fa08e4021962700ca46c496092b92f7a03846a68d4b05661a8434f8c2091fb2c5c121862f06ca0d6c11e93b711d523b602f938891bb06a402787aa90af00f49928d988c97083c10893b71a5517de0418e7287d71cf439b980c8237046c55988dd0bee1d9208dc5f90c0223b43b240839d060fac437873d0e761ce40ae8857010615c42cb8e6b0aaa003c9cf811b0c960d941a98675041236c49c2890525de354208dc73d0e6e19c431340839cd2046c230846301063a149788d70810739a408d84631ca2215c67f88fd01060faa67fce6902361184231886f0d9e35cc47cd8751b45046e42b886f080a001408d86dd11f23a1467f88ef1c6a199c65885f5089933fe39c8da1045602fa47cc11b10de10140028d671962113401e88870236359c42b8cff0e72465c9c888f91aa9359e08d886f0dba198c74b4cff8236215c47e88ef8e7a0d941ad87390c9602fc2d182368237215c43788ef02364bc43678d7111fa3552041c587000a368c4758d8d0b4606ec0dc8d1d1b221f6c04191f51b5636a46c1870d251e212a47ec3eb270a23f470281bb0bea34aa47ec3eb0352068c2fa8d2e823723bc42b83eb10de1cf439c868111fa3a3c08d98751abe06a42fa8d18823736246aa81a902363472477c65511de1a0474788f98e721cf442b88fd1cd24a043f6885111f123f611285a30ca523e6734855d0b0e00146d885f51cdd23be7348655000a23bc74785870aba5482477c86f0d9e15dc42b83eb1cf2388447781a92465) (ReplayFast.packedGroup 6 0x1e7c4a243e389f202ca03fc07f117902ce05983e3299218744eb454d87a25842059c0b30a9a16da300c1ad032e06bc782454d8c0202cc0a983e30a9a14fc00783df003a02b4456862d29be45dc04b83df1aaa35cc2308d6a8c0302cc0a983e3001e00740568601115b09c4461460191b2153429f83df0c5a22b4a6f8601013235cc8bb48c3802e541c8bb835306ca000410140b387c6005c007801d0e6e50dc8bb80b306a2541c33991b28b6f230c2db89c89adb41b483a81a11de135a6849819d2175359ebd092109abf0e74192982e9aab35b46b791769a9b3d8c231900e9a9755ccc154d49a4d20af2351d10d0d4644622b2c3810ac934ee0eb8f789a6f41f44e0d08d034641ca2dfc2491f510f8eb2d89c1001e0f8c1ef94c90b7e11fc2f994db00512706302849d092e2702690d56b07a5347612f866a9a334c3c6ec4cff800208124f3c37b03b204f24efc00106ca0d4c135820493b709ac3d549d787c60f7cb7b847e93a30e6c1b8916c938b0db418c9716935760ac4b0d14929c1256e1c088f892a70a0cb6b494d88523cba3c1d5fb01ce1e0a4a2d82b13d924160ce900491fb0e94c2248f9865e0f4a47ac10b30c123be072812891db186442144c3ae32513c26148eb825a1e143f083c0919360ac08496bc90bb0c641e0484d83821f0a41ec49528f91fc630d949e8fd7092cb5846a59ed23d9c7b2829503ae1d2231cc7270e563c822c8c3930289159619493808a8f0dccad043e587020f9227fd81f085210bc86b44f98e6e04bc8bb43e585060ca416043d586e657aa0c3c283065203de1d582f880ff008400783df00fe45dc09783511cce1d340c380fd01ee372a0c3c12f0dba140442640f7897a276c2db88c880ff0f7c734800106a61cdc39c83610a8e0084007855100fe12dc25e88eb1b9a040415f80f7030e1bfc75283d50d32282c36b89ec87ab1ce42a885470dfe3a941f08e730042005c4f384db022a37a20c3c0011c020f8473983df1cd2151c00b870b06561cb4747819511da4ea207bc07f096e008400783df1cd212f46e6810107c239cc00b80f709fe23d207bc07f09f61cdc47c89af0d3226aa03fc3df1cd21594000835306c201fc07b88eb129a0afc0c383d5083a23e21eac4d707be39a40008e0107c239cc2a383e50a6a1fac3fb86ed1c424b1c8fa84f4830f275c39c89df0a8e15444e886ff30ed03de03f83df1cd2000470080370aca0f8473983530e720d842a38021002e15441f284d5030e0a3c15f80f707aa107427c85350dfe1fac3f887f51d4a1fdc42e87670d06212c0b686a51bd238c408c82e9089638840cd8d5087ab1cdc47c884c830f061c1ea84f911f225121eac73912c2256c2a385510dfe61dc4a94187800238040aa83df1cd215941f08e730e7215342a383d50042005c2a882951caa23bc20e84f90a6a1bfc3f587f31d4a193c3fb85910d06212c41e8de902320ba41648e2100ae061c10786390ca63a72477c73711f226bc34d89aa80ff0f7c7348565000238041f08e73002e003c1f2870b11de135428288f511f214d44a287ed052a214472a872d1d1e499c0da807f1aa123e61f08e7307be005c007807b261d23d638580011c020d4c1b0828f057e1cb42218e8f1aa206d49d448ef800238041a983610a8e005c475894d057e0cac3968e8f11ea0654476c19d1c4123ae0008e010042003c147829b0202373245ec3e307ca3a84751851e90e75d5440b878a90e30dbcad0486f9fa212247e6486d825e16fa42cc26b2355215e24b8ffe909b26bc2db88bc8f570eb49184765870259fa2dbc5b70dbb1b3c1f083e307ca181420f8e711ce6147a367c3df1cd2399c8bb46a388463d1a350c42f2c7d1a5620f8f3e8d2710b421391068cf74654a69465784da4e82325c38130cd16de2db86059d023a0c8bb45f785060ca4a2045c5812e505a2dbc5c50b6e141c30285010bed181627d837f0a5658744f384a72bf6039c2fac78f104613022dbc5c50bea181428085b7137118162fa85c50a0e16dcb0e89c48c070e741e045f7801e04d400e85b7015a0f7c4dc80971f1e17d623184612b8117161bf8135001e00742db899d015a025c73d8795112e54741ef8f8f08c23e4a2dfc73922ed16de1f183df299211fc2f980932b810b8e17193268b6b14e42a1862a8b6703a40728a1a8b1f2b6c0738a108afb157c2e1457baae2134c0a245598abe06bc9da4535806e0fc2298c04b000254a4a6b400581023542000ce8300020014296c44701010fb657b830d15d1020e1bf917d2a3900160028001010621c49818d45018a35ca041c083023703247214083800a351469792f1018e3462002c0831aa223b42fa8d990a5a000408d85f51b02167c2d183ed000a36246d588eb109a4c7c6c1452d8a5a17d41f5452d8002111cb3b885687db00040418d813136165cc27815687d712246d341579a7612246a4411b800214d404184471aa1020e0008d8102ae11141f585a307da020c438858f0a5a046c297ce6d1d1d14b63318e8e82372c5c2328d7c810700049c985f306ca0d4c10483ed07d6055c47780851b02167c2d18445272e15f439d835b0e6e0d8428385010d824f6caab80830606046c39b86630a5a2cc45978a1f15de2c7c71883152fe514b6037836506ce0d6cb1381bb2c510fb60008157088a17cc28093db0b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b7c36081d1096e13349cd8e6881ab0004700855f006639cc17b873905d210a42c38b1115ce1b7c36c928d29ed01f60008e01036a0012019c0011c0200cc03e8e8f033a13ca03ec03300fa37342998ea505ee0004700835306b61ce41b085170b3649f475182c5053635fc73484d5097a30ac93c872d18521b64c4c8bfa80670bdc06a80331d1e166c6bf403381aa00cc7418431269a3542019c0011c02157c06a85331d4a0bdc28d811b1bd2110c0198dcd24da133c2ba920309024a8497481411aa203fc01593ee88871e8c3d2864f10a24a146ab8e211d46057c2bc98228067000470080330e761cdc0b68567051e3a8c395925c823703542998ea505ee0004700982709da14e4983926d1d4637346ab91e30acd03560408d511d06046c74180811aa2110c73485331d4a1cf439887370e2635f458787b1160a117c230845b1d2e07eca75862d277a2ac4c1385731d1e0a7c6f48ea3112a1a0c6ab881d109e035425c84d909511ec622180811aa21c4c6be80011c0239a42b480370a663a9439e851b0e6e116423e93c303f64ef43f68e8f10a216149d88d570caa5b7c7514713818a3a0a221ce6908863a3c2178004888739a42218d51085a3a0a221c59b1cd20004700835306c2145c02f844324fe37341628ea309aa351a299d88b05ed13ce8e68e2085ef39540408d5105ee1c4c6a48e8f0a661ec473984f31ae91ec60008e010abe06c4015842924ce21443d28d548a6700047008d491d1e157c17b87130f6239540408d5103623a942c28533239a39cc21492670242048c4278de91b9a1fdc06b932b29ed14ce6a48ea50a661cbc7478e55000238040408d51036238847088cff0f5a10bc3d28e692432457c6e645339a923a3c17b87130102354472a80011c0235a473992fb0e2639540008e011aa206c42998e209ad3157c0d8802b0852499c62a830b2719352617b8d491d4a1c846b54d4985ee1ec472a80011c0202046a881b1005635243938ea327821e8c3278e1123e238826a4c00f1caa35bc17b87130102000439e873b06a60d846a482bf183230044ab82cf05a238846f4859d304e1554739856f261d1c4e72a870b0e2635ac752870f1a923a8a389c70b1caa000439d83530e6e1ce41b08e8f0e26468c75187012d8614e46b442f79ae20bdc73985a90102354472a8121304e37a217bc00f1ae2057c39e873b05ee3a3c2ce8d770aa90bde72a80811aa20bdc6ba4d559aaa05b217bc587000238042af80811aa210a46b887b11caa06c417b91a324ce048c4278dcd0fee035ca7b84d7022935c61648e55000238040408d51036200ac1ad873906c2388417d82f909e639cc95787ad0f4a4f047518d5509de05b49a5855f1d1d1ec672a80011c0202046a881b100560d6c39c83610f620b246b88d791c420be408880691ce64abc3d687a527823a8c9a58d552e0a3a3a6bcc0631b6135de72a80011c0202046a881b106a60d842b6856f2ffa3a8c987829515ad35c61ad836105f6019c17e47b19caa02046a887b100ce35d23d8cd711d4a1ec4c368e728f63388472a80011c0202046a881b10b2a35dc3d88d789aef38842ca8d711d4a39540008e01010235440d8802b0fe635dc75193c10f46193c6bcd3af1bd201846d84d778e6e1ce438e96c3254635ac25b8e69257e3a3a6b8ce21009a39540008e01010235440d8802b24861eb43d293c11d4635dc0348e731ae233fa6bbce55010235446bac1211bd135c6951930e9a93000439d83530e6e0d846a44d6f8002380439d8737051e0a5475187272e2135262b68d492e2135ae39d87392c3d35a692f84d1057935560008e010e6e0a3c14a82931d46373438e940a9a3314e437f4cff86b60d8436682fb244101f60008e0100fa390c0408d51036a066c7478e21141747bc6d8407d800238040d681971aa201f47104a01a94e50e460d49ed863226aa09cc0e70271275eab191492f45272600783b1038a0a0c8b495b902665b6cb8580232fb65ce24dcc35d069e0af24d9c16703c116ce2d9831f06322bfa2d9cad5064a2b822c7c5b30b1d26be007857729e926760078d872a0d2656005927486470c8c4bdc261078925161b8985c901f208c40748d984ce19ba461c6cd22e521761b6885c8c070dc430148bd87661d8a456c2652af91b3e1d586ce90db0ca48f446dd875a09ac8cd46cf86524eea302c60520f242040db8ef48c0b181479181ad21791816c2581ab1e2917261d4933a8b6f01cc12c939c8aa357b40cd81b5216514fe0de81b31df113e62e484f9035606bc0cb90a289f335a40cc967c87d70e9c6f743e38e6a0ea4b5543e184be19ba1efc1ab211102ce1d3863b285100761b28cfe802f10942188f2c801f003c00b801d017202cc8bb83df07d636721efc3e11b3102ce00e80170172003c1f0951280ff4224c0b9094801f02cc0a883e3016604bc8bb800f0e7e14fc1f0855107be01fc7348e731d06107c27c897a87c70f8c007873f016621b429f85510dba26cc03f84f98a02141c36043e3801e18bc36e86050d9e01fc34883e311164504a4d43e386e61d0caf385f308c2148ca64899d0a0226e2010c523094e03a4a3b400f816613e41f184fd0a0e27b44d780b3025e0f840108017001e0f7c8bb811500f6042468c43e3816621b436e83e3132a282c50089af073a13ec4f6944b1146) (ReplayFast.packedGroup 6 0x22fe4548099117d373e006801b015646b4b864db3ae820532691d4b72e8e054a45ac15f02ba58444534301912e1f9c42e42cf86160c3449f429382be003400a801f025e382407d8de5022622d414988b3020e37546e88db3059e048c0738de31a46252418087210a0a375c6ed8ddd084a2502149c01f002a37940898e5302be057470582931b9e0b346f54e0b9b720b346d948b5803e00546f28113001a04bc70480fb116a24f40728db3021213f44b44de586b2057c00a801f02c63792704c00d003e058c0ae82bf057a1ae407e4e05825e1cdc1c9918c9bfb01d40964dfb923e37d6484869b124137be48480e5115137a6b0983c49bcb0be4bce82fa9bc3257418c8990936b251c34f89b49bbf0d2c17c4dd984b20984127890d120e0eb4a664dd391be02544534dcd84fe5db26e5c30728b137263038763069646ca6e3c6f523e51bde37b875c9b831254a1e4dbf8b364c426ddcf5b1d4e3af40618f5e9b5736ac771904d024640426d5cdab1daa048480e4dab823e047478f4da9847a1bb411b4da789f2237a056c011000e02b26d2d5150295368e14194749b4314a404b982e9b3b1ccc29187d6904714a4073813907d21e443c78811104611ac28884c09b330e6c12895a3242121ce4398e7a8927126c20384929b23048c09090129b0f09440674c6d82a2311c6c88bff0736452c6c38c6d27ae31ac0a88c47064a25ec5774d9781d2365634f81849b2305446238d8d873636268a5885c9b0f0544623839b029a0dcc3cb87dd2aba53826bfd14924210efe12383be9afb15b48db4d798c5e4822379c6f70de614ca6bbc37328c20f0a0c2d175030a4cea6bac3690d121d324d7c1c5046e462c4d782029ae7096cb4b4d71873a0db429597589adf0d1499d4d6b8fae1e6499d4d69ad7a052a6b1c38d0e99355e3b081030ec51e36a1a921089871e34afd40eb8a4a03ac2614d55874a13820c2c8230f35013e015819b009e54bc0c241ff83de07fc1b442d185a20b3484e4d49a08a0b3c81d46d38a860cac14185450a721b4a6a3d3932fde1212697c3912a065eb48d9860f0a65040e2cf91b30bce040a67fc065082930ae2f385a10a652fee0659133027921861b9942510c20f52505c70526ca1bfa44ac0452ae2100c429c5790ea1213e2f4808908ad003e00795c4908b003cac6481d801e5f5a3fec00f2b511ade00786b68ff7003cab247f9801e56223fbc00f26ed1ece00795988f63003cade46f5801e1bd23d1c00f25711d3e0078e5a8e63003ca804713801e361a376c00f29e90b6e00782da8c17003c30546d3801e5512368c00f29d1193e00795408c5b003c98e4609801e53422fcc00f298d165600786088b1b003ca62457d801e514a2b3c00f24891556007923a8a6f003c9064535801e1d3a081c00f020514ce00785548047003c01144f38cee4c5a26cc32b23d112f62ca849d270615f2254c4cf26fd117e26791e688b701049e54443a6f60bf40c74409861a5da214bc001081237d46fe82971b6d10266e482950536370208dc001023637c46b181db1c6d0bdeb0e8cbe85cf14acc17416b8536356208dc00102d6046c6fd416b83ae07546b9411b83b2357203ec197035a34aa02ac0011c0a37c40cd8d2e806700cc5f1863317d100ce31d86371a09001601980051d1e000470080811aa2066c0d68e211416390a019c0051d1e0bdc396807d000a3a3c17b80331ce601540b5856f0e72145c9a78ea5023637a427a84db165905ae734841f1d0501f602a80051d1e00cc73982f700fa1664173407d80aa001474780331ce6145c03e84f502d6046e98f8d51084e3a0a03ec2f7006639cc0028e8f00aa01f4752811b06b60d8459486d915da0c0c2ce82e79afe05aa08dc07d000a3a3c0198e7305ee4ab47108b290db24abc3d687a500aa001474780331ce6046c0b5d271261d046e17b80011c024c1c9898ea30ace373206ac73b0e72166437f407d806639cc2038055800a3a3c17b873900aa135c396807d1c4262345889877161901f600780051d1e035474e859700aa135c0198e7305ee0004700873d0e761cdc39c88e9161e2c4493e85551d46155c2b78e6900fa1eb495782c90dbe1c2475240d5806618bc02bc2e71d0501560028e8f006639cc17b8b0902363a742c680550ffa1ecc06a8e2100ae060c39c863b1621035628b80d480ab1bb42048e2100aa4ab46f4411b801e2c240028e8f006639cc17b80011c021cf439d87370a2e165c4748b0f24fa155475185570ade39a403e87f90dda388406ad2ad09ea1c84963407d806e1fb43d285350d3e05b2002c00505ee035439292c71c4201f40198e73085261f42cf8e9d09123a0a06ac07d006639cc28b8ea50102354421480d51bd213d426d8b0881ab00cc73980811aa210a40008e0100563a9403e85870abe16b41ec81550e6e1ce406a8e210886499c2be870b1c6205ac32a82c902364abc94a8e970f5a1ecc36b86d10f4a14dc66985f91089110e2148587109e1fdca7b84d7254e36c20b5c0331ce610a40008e010056161c2af87390886117c36d845b29ee48940b5445fa52a1b5c62c445b83a216b4718870b08520004700802b0b0e157c1ec81550e6e1b6c36994f70ff21fec3d2884910a605b42fc857d051e3a5c32a91c288871cdc39c8cd30db2315a08dc0011c021cf439d87370ae6)) (q (ReplayFast.packedGroup 6 0xeb400d80b705220dd4124963886eb003400a807902be58bc46f4291870a01fc1d68015003602dc1d5800d003e05744858973127a0704124979906ea0f8c7de810105223e721c2c01f00fe0eac00a8113075a006c05b83af072a15242a98701070a242c4b7893d04920c7c1e48fd4870b057c1e68249070a24221e6cfc91fbe0b4c7d441d3920e0eac1d68927124a1cd400a801f0226041c0e987992de9074e1d583ad124e0c2c13f8375072a1f243ea81d30792410a1c2d78b123d05ae03d816a852758c43c5416b82d60856348974682d701fc1d683ab075e37ec0b582150be60ebc1d583ad0fb20a4c34d895f282222748aa951d02a222ca149c7d906fa255c1c28a02842b154c1d783ab0a921c041d683cd118a08541be87d90bfa44b41498957140624d413f83ea842b281c4ae8973042a24e21e6c3af075a0f323ecc96f0d3624f21e6c54f0a92194c33e4385926a0704399839504fe1f64452942e85271a6c4af86d91279076e4aa894682d7281c4fe895d12e624e41ba811b8382525203fc3cd03b601fc1c2800d00360a4c0a880ab023617cc46a85410aa61cdc361816b2a1622ca0b5c15d11a20254b16816b1ab9234639b88d11d45235639b895d11aa02540728d58879b076c2a0855300fe1cdc1c286c31bf63a8a1c2c07b03b701fc1a988f900fe0d4c1e9807f03b601fc0af815d070a38840cb8e00870b057c478805483b70ca447d88e50aa61ce42a4870112061b64752407f82c2058c03f838711d101fe03f8161002a058c1e681da80ff252403f8381070a01ec48f438592420e042a085530e1637d436183849153057c0ae8da6870b0e04484838511520574ada90ff2122038cc2a407f80fe25224aac69b1385076e1b4812f12aa541a03fc38500fe25540ae81db1a763dfc0edc15d03b6076483e4955801a006c055494f830240f24a4c16102c623a647483689237068c779490f82be057469b48d191aa1a6c46846a588564ec20ead081217a07547c442959ada3c340cd909280ff00a48c6838507020dac006801f02ba006c055807f11e203ec14a8dd3114e238c47f88df05ba14ac0728795112e0f343524295803e003407d815f02ba09646f780731d92065c765407f870a003400d80ab0702057c0ae88f1079a01fc7ba8f7b1efa066445388e311fe0a54b16407f82be05746e9807f018a3c3477781991df523c6006801500f123a60068015003604bc0559506918b25544f9869b13ed01461c1800d02c2057400d827100a2603a364c25b04ce246a180c15f02c2005400d9763017209041d8896c852f253c4cb4293801a007c0a880fa80f701ec2a0800d02c2007c2a981630602054407d85030d9223141e883cf07960a4c1b48739052e257c4a4895d11660ea448792b7020a041c07b893c918b140c00f800d0602054407d815f002a05744628949121e23a4471807900e63b3c76481991d9523a6006801507920f34471807913012316281801f001a0c040a880fb00f60054474830507920f341968079118a03944c088ff11e22694472498182be05840b1815d1c060da402a807d1b6d2316006801500f215042a986c9003e03ec46288d5114e243c34f8ddc91d315042a9807b0d92007c00680fb002a01e447488c5114e243c4c048e9801a005403c80e5130223fc28388e89303057c0ae831d1ada405c0cb901491d3003400a807911e223a403a97b481ef057c0b180f692db25d48a3896c860313f4180494fa28e2622180c01f002a045403d89e9060224fc4a7810930561e5c3cf87dd114626044cf951b12bd267e49f948707aa24f24c0c93f06e61b344c0895f290e1d8449e83b5059e267a4c0c37302be058c4eb86df29c2249449e830524b124be36f8dcc860324bc1808503130124be03d89e906f20c0418c89cd125e25a61338de8925f521c18c89ef13c225a4a2181071bb624ba4f7c31907364cec3cb87dd077a090c12889ef076a53324f7c503125927361cd807b13d227341bc89ed13dd27a64ae8de1132227a41b6839b30561e5c3ee83bd136b098447f43018602054a4d2c27f28fd0c064da800d003e12dc08085410aa601ec3648015134a0c044c8869f00f2239c6eec0731db10c0600a801f00360c046eb8a07290e044c4b9810701723e6a6edc2512f95375e1cd89cdaea22172180c39b06024d5a4d2c00d003e12dc080807b134926d6006801f096e040403d890f01d2269649f895d0736148c4d2895f13ae24944da8955139a24248a58d72939b0dcc0af826d071e603c8a185f307621d1ca1d893c936b099cc1e968d1aee24242fd954f1369269649f807b12ba0dcc1cd812f0e72521c49e8107059e267c1da9443231a25541c7983d1211267e1cd892512830944add490f81ce03a4459407b8a0e003400a807b133e152427e84190a061504200801f0202057c0ae890f1282273407388b3296e1cac393961111c5243e283800d002a01ec2a484fd0832140c2a0840102ba03a44e68dd71d923b5424e89a5286e243c0b388e89baf141c27e85030a82003420080150a92106403d80e9139a01cc47449cd939a375c813842d2041375e2118427204527367698ed1083e3b524cfc50309fa141c4e680150a92106400f8109022a267c2a0800d0802005403d80751dbe3b8420f8ee29bab024caec4dd1801a006ca1b95cd015d) (q (ReplayFast.packedGroup 6 0x544028462782c2058c39c83af06d10146313893900a209544fb4627848605840ae83830406024cc0785f32b8222bc028825511990eee16586270775244e39b97788f57025cae0462784a2098447042cb876e057c0b0801502ba090c16583830f56491c10142cb85960eee473815f001a005403980790776065c78543bb82ba3be2165c3b702c20574121891f060a0eec08d8889071e603c10185f3015226d4489888b0a9e150431382cb06425ca4481491f8486153c2a0811b11120e3cc07816102ba080c0548627059617cc48f83731369248e1da836881070e74041491fa9c2243c3ef89cb140e455429397909227058c0ae87432f221a4429382bf00f6076a1dbc24300fe0eda487d75129c1242e0af890f11f6427c0ce90cc91f7065c0d790b291c735b40cb81ad1df923561cd977b2aa9234646a88d08597057c0b082ca8b770dbc6cc43c986ee39ea1dbd7f504c20964486411b802a046c70283930b760edca1b8dd1028a0f241d8976f11c64bd46dd48e3877209ca1e4c11b07260edcae694371ba216ec1dc88e30792242ca2197f12ede09cc47d490b803e005408983c90772242c4ba89231396041c04c83371edd242e1e4891307920ee44b3890b01320cdc7c64913a9e25da41b7891e876f16ec08d8e0511c60edc1da83b1122631b44f994f113f5244e1d883c9072a242613385bfa2960f121dbc01f002a046c70283b70766044cbb785bf2b2a31b22dfc11b076e210c2dd88e31c0a0ecc2df839304ce007c00a811307925dbc1dc8ff106660adc0a29793208e244c0838926876f16ec2df8691023638141ca88e3124a0c944998267076e1b3412243b78b76238c1dc811b1c0a0e54492832512660edc0af8909126a0bfa499c933127b09446f44935820a099cad383c4924b27cc50195f71269242608d85bb07725dbc2df8393002a242413c82b7028a4bbc0af815d122624cc47082672cc5244e1288fe09213238ca8485ba916f07ec42145bfa96e046a2ddc11b07263814471815f002a057442185bb0b7e22dca1b8dd10cee051413983b111ce4bd419b9610916f16fc471898d0236381445b85bb0b7e2624471898d0236210ca5b83931c0a005449482772ede58540fd8997028a0ecc4b191c7062a041c7d588bf856e0cca2dfc151023516ee08d815102360e4ca5b85bb1ba238144718989131a0e542df8255125222de1da83b1132e53c44b145bf9baa26222ddc11b0726238c0068161002a05740a2815104062634486807911ce01cc193825925c63c3208dc889117e22dc4848dcf0b7e046c2dd8f7e9213025404b890d235a25f246ac3a5125116ee44488e3117e263445b85bf1312373c2a485410bb6239c13d85bb235a25f404b8f98917f058439b838702c6373c46a83cb06d2003400a8079234a346a2dfcdcf0e6e00340b0801502c622fc2df838711aa580cbb783cb00f2346c1b448bf9b9e244c2dfc8891b9e16fc484897d286e243449f849702ba42240b388e68b7f50dc4448dcf02c605741c686bf236657342f985bf117e0af4489890d116e25f429494d30f222044aaf491387a2235245fc00d003e03f22dfc5bf117d242647185410aa61864242952b0e95241e1ce8399127523ee19b8fd491f312d4a0648f1894244d4ae448e987620c0a471d3d700f5046e0b0815d0486235408d8391040523560b0815d070e080c03f48d192522624afb8996916745ec90848a9911224fa442c15f07060f2c7108e1f23190b2e1da82ca8fab057c0ae854c8e03058c0ae838905790f2619283c88d93057c0b186f105f516fe04a80971225130ebb8954a87d7058c0ae930087c70b1439582bc879b129c07543c9861a25ba1c2c19d1a550dd682382d321a90b46083966e859f0dc426142cb8c8a08e2148c095026d091638a8885078908461c5814482d75a6c301411b8d92262412f890c816f0b3c49e831912c501fe03f80b7075a3764470824911bd02de03f83ab023602dc1a5816302ba0cbc15f82bd04221ad40b583ad075e0e540af82910e3613e4454890311c223fc0e0873506fa041c90982cb2085084600a91c6816f05ac03f83ad07560ebc00a801f042202dc49142118aa601fc1d783ab0a921c040b583ad072a057c00a801f02260b4412288e111f61b64083903f04225232122c15f02ba091436c8107206e065c81f4245923e091449a42d182be0dd416886d9126a0604083903a86eb23ec36c82d1820e4112148c29105a2352482142d185a60b448494291a17e0b44822416b823601fc1d5890b02d623920e9c15f02ba41f4c2990c082d70eac1d68927048a0d2c0b1815d03a605ac1e482be83a7057483e416b875615241d68927048a057c0ae8291033a0664b3190c1219a112c93e411b80fe0eb41d585410aa605740b581d30e7e01ec361811b121624f449388e5048a059c83d411b80fe0eb41d7811b12be0dd4491411b8a82154c0e9873f00f61b0c03f83af07561524380816b075a057408d8907124a24d447081670db2423a08dc5410aa61cfc361838511be23ec471837d02350e160af8181213642d412286d9123d0dd649d837512050a460af909e83a7074c148437582be0574122818102ce41aa148c07f075e0eb449183ab12ea005400f80b78226041c49d8015003602dc2df41d382d601fc1d681d3003e01fc1d580150226) (ReplayFast.packedGroup 6 0x154e00686088aa300342fc4549801a16522a0c00d0b1914de006857c8a6b003429b4533801a14d21d3c00d0a65008e006802283a707fc0bc405380a64aca0b0c63b1099057e0d68f0a82bb068477c407f9b3606840d68fba80a3067c0d58eec801b014403f800d1216074c396807f02be00340ae9663121615242a0844b0bbd046e1d3915a80ff046c47f807f11ce0e6c1b98051229901fe47f800d02c2057403f85510706024c10285f302a257044534551801a05840ae92f700fd153e838854f2162066c7a4454f836a067478343eb9afe4792180c2430f850b369099149225d0a5e8418f25033642920edc36d11a903deb0590a9210e066c795407b833242ca00fd0fb21520674843401b8a4e35da00ac5512bda41cc0d4908c801b03dc6ee801f00f609bc473800d002a006c05c8dec81ef007c03d80f702c2057c32283b50482005400d80b881ef046c503801f00f609bc08d8991073a090c1368921016f452cb60407b803e046c2a7854102be003400a815d016e01ec1e883cf0c4e09ac03c86291a4a3a5447f88df0bfa23da03dc01f295608ac31783b50e72046c12185490a82057c0ae80f71312264424e87691ba23f1c7e9890d071201ec47385db120903de2a78541001a058400a801b1112280c40e862900f603dc14b81db1bc237a214bc5410aa61b0c462900a83b717f480340f78a82154c3618dfb201502de08d824301ee02dc4cb8ddb140d058e1b9914c816f046c07b801f03b60b340b180b7052e05746ff854f0a9215042a98a030ff2222403d86c3115226444c6869b21210a5e07b801f07620a5c0af815d20e6003400a807906423be484381a9066e1cb48464163803e046c07b88ff11ce0dcc6d340b781ee007c0ed815f001a00540b1815d06020fac854960b265e4bd492c8701016d0fae2a4854102be003400a815d00f2154439685da8603007c0ed85490a82057c006801502ba06640cd819d0d920ec43ea80790aa2176c394872300f60fac7ab91c71dd60b4c18047d58a92150400a90fb1e56176c97a870100f51b260cd80f7003e076c166800d002a01e42a785490a82057c0ae85511a9e176c3fc807a859b046c121815f001a00544c08e21059a066c6e742cd91fe360447341db84f603de00f811b0a921504006801507a20f3c135815100f237542ed87d5116a23fc46f954911ed007e2a48541001a005449d801f01ee0f441e7815100f237542ed87d511c2240cb0a88f681ef24ec13c401f81ee24ec4bb811b0486076c364801f059a24a2364c0f702be003400a815d12c60f441e786271aba2392166c243023625dc49d80f703b6007c2a785490a82154cbd889890a9e15243269248803f005400f83d1079e189c44281131ca60b346f341db8736076c4b9912f020e569a0edc88907360ee41b983c30fba1e5c0ed85270a461b243ec95511b3224b23ecd7bf13791b262a985410a9e1524bd8807b016e1b0c1998fed24261f620edc37307861f7c8aa88891aee5a342f986911ab2050405483eb00f62314a4b81da81ef24ec967815f002a007c0b180f7076636da07bc0f712761b240a888d10aa615042a785492f62241c49283251fe11b262a785491276154c2a097b11112374c46840f7927625dc03d832b0e0209e403d832b002a0f2c07b86c924a924ee4bb827112be239c494893b0a9e15242a0855302ba5ec44e5818112c60ecc3b18fc70cea2412501c12f071e46324e5c15f1fa5257e4bb893b11120e3c39c812f231a0ecc2a985410a9e1524bd8800d002a007c03c81131bd65654472493b92ee09c408d82431bca265c49d8a07120e558c3ef9155111237644e585272d1a35dc34885f31ab205041f5895f0fd201ec5014de592ee09c46f288e70a9e15242a0800d002a154cbd88ded80f237ae0398ec69bcb046c1218ddd11fe378e19098429bbb090c6edc373229d3766054861d1ab13756704807a92ef154c2a0854f0a925ec44bb8dd387960f3c6e8cdad1b6246324bbc9771ba224324bbc5530a82153c2a497b1048600546e8892903823ffc3e1849b091225dc7fc84fb2379374608d97d90486453a6e7c0791aa136de17d82f90df604526d3c75308120c026c0d7512d2d35b61c493649abb01e46924d5982c205741c7820a9a930dcc2044d3ba8aa52943ae4d378cfe179c3404847873a5134131884685e70bcc17683689097118c20f93c32536212a695c28929411b9e373828b05f9349e136918a94cb0e4c3a849fd8ada15ac3a549fb8016001c08c42df85d20b7c07049f7af4a2b1a35bc32b0d6d07fe00081fe85a30e8416849ed86da27b209cc52502711a8621586a093e70d54b9b49ef8ce2467a4f4c03b265d27861c1965c90db0eac436436586ae0d924e6cc6d14c9213e23c884e803b0d4c00e49c38c224efa4dac0011bd926960008d26933f00046f84981800238024bec0392cd925d639b95d292df1cdcbe1496d87625f224b3c3412d7d25762d3958292af04bca5a4955867a395a4a4c38727d9251e09893f6927f0e2cb5b46b787621ada142c35f050924e60fa9810926b0c54a0c4933862a5672493c0012c55247e1be953e8f630cac3d848cd9b024e62457c56b25611ece000956887770e84af8436586ca1eca1dbc393230a1894054954f27be550a11fc3af047d0b2e0e2978480a30edc16583bb0236)))) (q (q (ReplayFast.packedGroup 6 0xf6432080bd08263fe23f2c5bd1bb2265c4f145f58e1616f42dd85088b7b13dc27e84370b760f5c1ec83db0b7a26c450289dd00ea127c29085f5106610d446d8a091002281c42145bd907613dc27e85bb28861f9446785bd0b8a17d4404c49f134116f62dd88c7117622c4419849f04a2373c2de9437013222aa3f2c83b2886485427b84fd08b216ec1eb83d911a220244d489ff12e224dc03a849f06e60e5c1868251086a1f941de480989fa13dc22c883b11a224a490a83b90b760f5c1ec8325129601d424f843510121e246fe80e304220514199834b21c613ac3b0494b935a20cc4d0492989ee04bc39c85bb07ae0f649ee894b27b224a24a5c3d707b21d74275910692534f4488349178eba59e48db48d1825e52dc42185730c0e1bcc3ae86410aa21504343884f08ae4e1c2c8483b89ee13f46ec85bb07ae0f741ec89a713a6234441d80750a4252dc24f8691086a12fc4108800919f3734469483b9076233a479c07511d523464fa89d3106627e241dc5f513a51de62dd89a7135a50dc48845bd80ea0f5c1ec80d3086a200c3bc44379bc21cd42dd83dd07b637ac27e84370b7a14a46e688370fba280a2dec39d0e6a37641ee83db119e231c469852110760c9441b8dcf0fba50dc1e0836f115510de2dd8de11bd613f41ce873507ae0f741ec83db0b7a23cc41b88d1137a1f743ff881f113a2174a8d894b12b2250c25f84c10e1a047421b48f388b216ec1eb85210a4e26844ec88432fd2127c88645bd8b7637846f584fd0e6a0f741ed838b122e1f743f088370ed6148429389a113aa2764192874d0d221c642de88f2922f16ec6f08deb09fa0e746ec89290a42149c4e989d513b20c94a1b83c106de245a494c5bb1bc237ac27e839d0e6a37641ee83db106e23444de888b113a546c6f289d313aa0c9449483c113b20dbca1b89169bcb0f6c1ee8837103e202c1c585bb07ae12fc260869101c6047c1088de501261d34235849f135937ae4cb839d0e6a0f5c1ee83db139e142429085f5106e26f446587dd103e041c42e84bf098225ac4a8869101c60e2c19594689bc31cd428184f7132e27941928de51bc227aa6f2c3dd07b6149ca5689889bc3265c4f283250b76268c6ec89e3073a0f5c1ec9437123253ec03a849f0fc6201421a4ddd88d2203e40784be9bb31284403c39b1ab11f9640387e49bab0dc418c93192855281e2f98a0686b30d641a887309ba7099cad24dd1876a1cc26e7c8d70bea27626e6c9d50beb0f5c1ee852501ce17d4b344dc78efa566a6dbc52b0a4a27626d3c8d1105a137a6cdc52b07ae0f7407385f52a0935dea2795fa9ae71df4b274d6f87ae0f744bb4d5d87261cc22e2c3d707b6572429485c49ab30f641ed91d30299355e09a81529a5f60e4615d5cd0726054a4c8c9912675281e406846894070c9430149cba51611aa4c0c3dd07b636744c049c980be4bba41dc73307ba0f6c41b878b2a0a20ec46949bd87ba0f6c28987a10295265ec1589918f3646bc485498d8fba35ca4c4c37329c12606416890a8037099c00d497387ba0f6c289895d8f42053241cd403107124ee2fd951c90670f5c1ee86990a4648bc71944dd89ba20ccba6492986e60e6cc1f45bb8a0213ec28383d707ba24a441085bb121620d43d0982b127625744b789730a6625d445c852512ef039c2604975921620d43d083930e620e5499d497387ae2664ba386912d16054446d496f921620d43d085c892c705444609839119d257649d850709f6140449488210b76242c41a87a1305604244c185332dea277249dc50709f6140449488210b76242c41a87a1305624ec4ae89d9130614ac4afc151118d25761ee83db1b3a14944c9815111ad24ee48588350f4235bc46845bb87ae0f744e789e50b7627ac486c6990a4612fa2ddc90d0a4214944dd88cb072605444c3893b13e21cc48d683b5123216ec498493b872646b4ae6891913c6171e1b785c69253140427d8799105a24a448589cf0a4a232c0a8955b130d24a628084fb0a0e24a2496c151119524a6416879907ba0f6c48589cf13ca20ec4f5890d103e20a441b87950e6a27c429989872cd2484c465896b124b0e4c490c3b30e6124361eb83dd097e130434880e7296e232a41dc3d707ba0f6c3998699283a20ea485c3dd07b2042426f490780e60c7409644c7870248fa262c4c50a16131a482c1412f2e0402481c1ed0f6523fe14193e9058923de87d8f4d034a42ca473c1c5069a0a241028d270086008a472c09711c3484412a917a91bf0e7c0c0824f04252356a15960d1b9923461ed83dd0fad137628586d709b9183630683a6891f11440a687990f3a20343bd876d08d60334211848e918b1cac392874d06961d8245ac30b061a3032454c06523ed229e30e885885570aac9cb488583820924b59481d839602423fec1c504811fee1aa918e803717ec00d47d98fb203940748a788fb329540738c148fab06bc0b6400d801a371a3d8c00d18551bce00686f282070034081474f801a34ba398c00d1aad1b4e00686d28e5300344e44467801a119a380c00d2e891bd600698148da30034ab746c9801a1ff2361c00d12dd1ade006895c8c9f003435b4645801a1fea316c00d0f6118a600686f48c4f00344ba460b801a1d3a304c00d0e6117e6006860a8b2b0034368458d801a193a2bec00d0c59) (ReplayFast.packedGroup 6 0x3402480d579141517de54b85f718c5239e138895a91b70c34aba48d787362cacb9488d384c24f92465c25b2f9d231ebd28d0a91830a0ca2048bb80e659ea3c4c3290f1122e613280732b2d22c666f869b183d13062608c3291570e94039824f2739209e4138be4912b5e8c431d213176520eebd28be6906f045cb808c669063041c632482f87521cd4bd181c128661b34b4c482996be53c45ca48278fd22e9a367c6cf305221b2412c3152841207e2fc88e6902f1ba43ae480f87221cc2404d73b0e91201e31b921123a23702402d7892425200e1a195b32e05046617680dd0231200619c82fe8233019c08c47ff865e5b323c4c381050651042dd477986e6504489d985c8def07141d89169228655e400e818b0bf1189e295878b1116279ca8e45e98696501a2ddc799113a546cb7a86cd020a1b3a271c2712ead13762e9868089a714d43a544c58d720f92260c3292d99126639c87631c720d2c313851f0bd246ca246c63d1b9111ae1cc975c886b0c641cd8db287bb16641f085da87b70e4c1ee946b07b61642219c09f014a008a1f0c56d0ad629921eec04922be518c53243dbaae229921ecc36d0d3a13141e043d784ce0b321a2c843296e181c29a86410ded0b5e4aa82d6842b0e4c44a85910092134c201857514c904ee395874c81d70d140758151042a04ec465896f11b504ee09d83e10a4a0f5c1ee83db0e6a20dc40f8976827708541a289f1021204ea10ac0eb02a211aa09dc3e10a4a03ac1eb83dd07b2137c403882d0e6620845048215097d03ae1f0834501d6261c1eb83dd086622e429280e70982207c41487970f2a04ec19d933a88670f841a280eb130e25bc4c0899912ea264a1f0c34501d610d44c383e1133216ec4bc890b106220d440287a12676484c1d289651256521ca21898f0866262a21ac3e1068a16ec1ee83d902a211ac4f889b10212137c4188805093610d2235d85b0d9a14cc1a283dd08d6481c4f5446b868a1ccc23588cb0a560f741ed85130f421e549099211285644544b5893112a22464238c26b0ac911aec2d86cd07ba0f6408484e3106a1e84a6c43e1868a03ac1ee83d907c2261c1d4810912e24cea1f0c3a913220f841a2892c87c311ac1f08345091a11c44b789ce891b0d144b789e488e35e642dd84710a5626b41d4893688e31cd41ee83db0fae5c92235c3e10e6a03ac2dd8979131e260c235892912fd11ae1a280eb130e16ec4bc83d907b60ea423589933076262c3198499091a206c3d0933a88d70ea41a280eb130e1cd41ee83db0a5635aa1f0c3e107b2137423543e187c20d144dd834501d6261c2dd89a30e161cd41d4847113d660e44f185b9094626f2238c52b12e50f8629483e108d71cd41ee83d907b61b5c41743e18e6a0d142dd892913450d163ff84f7068a0f843bc846b136e10d4400882110061e22235c77907c21ffc27b8471086a2004406895f07ae0f6c04b852908d511c61f087ff09fa11c4404882502a2200c46b890d11a520263bc83e111611de61f083450ffe13dc2dd899b134211c440b89ac88e314843ff83d707ba0f6ca4f97470be61a446ee43e1868a16ec1f08471133612844d34471893e128c4df43e18b7613dc1a283e10ffe19544048471093e271c0a8943711822454401944f29c511c61a287ff0b760f5c1ee83db133626b43bc8521293e5d1c04c85f30d22203c23848098b7613dc1a283e10ffe202440bcd9b02a222ea404c5bb09ee0d141f087ff093e366c3c4c15111810f8640489b6868b13dc2dd83e11342126c27b85bb07c2268427e89d5068a27644e9434589ee0f843ff983902a2231c6db834487c30f846cd83e10ffe13f42dd8803104a20a440287950f1227fc4d49839086a46b4a7188168f130f8440188290f12209c07396931201209e4148795104a20141f087ff0b7660e48d694e31222205c21a48038a4a35ba1f0c82708b21ffc27e85bb11a622ec41d84351002200c4108863121a235ca4f8963235a17cc2dc83e1115524361eb83dd121920ee2dd8827093622ea413c1510ffd205e48e84a312211ffe07585bb12f2126c07584fd131e16ec4bc883b12561ffc4c59443104e26623ffc3d907b610cc3ff8797102e484c24689650c5e18ccaf2899890770e946ac4839873e041c41d434587ba0f641ed8d59068a20e2494c49f0a520f5c1ee83db012e272a467c453074d209e1d48d58900f0f741ec8da6898b209c2624437871a2482075c0eb093a201a075c5bb086e233c4cd8929134e03ac27b8997134503ae1ee89a1129618648d9874b10860e3434888bb01d6250a4ecc5b9137910ce1eb83d90b72126421949bd87ae0f6488c910d2586447a4b8d20509bd25663538594925316ec4ac84fd125125662dd8997119e268a49bc49b1ab124a64d488cf8936201a458c805086920eeb7180d09067104c20a8539000e0ffa2fad20327ba05122e2c413286220ca2dec3fd07f6001c9d24437886e16f42e2899713e117162de85f50b8a265c46545c58b7a265c2dd89a3093e1712419c6410eb917d62fa85bd0b761424a43839b132e268c4b5849f086a041cb2087fe886b0f5c1ec8075086917d62fa85bd0a06265c4f247e589a2132442785908beb11642de85f50fca1c2c2dd83d707b220cc3ae876306960eccabb883b1c1a441a41dc4cf07fe01140a24833a886)) (q (ReplayFast.packedGroup 6 0x209c6828cc117265bcc03a967b0f2e189a413d549104d17961c189e104d65c9c8c9832d0f321792413d147173118c61d6985b290e1b343188cc118c601d424d88052cd630b4121895a8c63140caa4948730b61c944f08b8f10ae2d7a2c5c09511c1012e0ac8743009602f42c580bd0e720ebc904985b0b3e54d495e85ed0a9644c44208630903348445f24631a00e36b480284c7121a198c7ff45af9a12587467a404b809602f42c5c0bf006640222b0d6f324222fa2025d20930b6521c28382c70b3e54d4a1892bd0bda17ac02582dd0f1602463cb8348809702f4a438093012a0244241804b17262d1c5af85af16f1012ea4383af0e720e0c1058d3b01024e5c025806d29e621120acc74302b2162c2b0826f288618c440c8cde8c6305643a1858b0ac2510cb2780970f161e443bd9729165a125c03980cc8ac315845ea86312ee20b72318ccdf0a5602545c282710c62206667194f12e7e316c2b28c1e8c6302545c2827101265b6c1c183af2412616cb3f864124221e643ce877d0f8250ac60f83291202316c0df88df16291586b2780970f161e543cb889710ea19ec2b0863106fe14ac1388565104e5e8c40c8b2c90eb0dfc904862f10e52066039824f17f5162e0ac87430a56162ca21864b1032338c60f942b10c75ca43c5481982b21d0c2c594432c9e1e2c3c8879710222064b79956117312066a2184e30dc35bcc2f2458b8a56162c5ea86e119c65bcc3cc877d28565414b248911183e3354071838311ce0cbc35c943e8dc30ebcc2d94870d9a316c90888050f32307c3be88e71221162eb27878b0f221e5c3dc858b0c62138c2b088b32de62fa2271c38309c518c644a85e5a42631a22c5d487069115865a397a317310d26908886282b31d0c31881590692245cb9383a92ba224421a4d2090c5e056c66e8cdf2a925cfc5c28c1f07062784135919306521e649098c5a82b314ac3858159122e4824c2d94870c5e1b340ad8cdd18b655241d0810711aa2e143ff8c1e82b70dfc439415981d60dfc3999727075224443c5879522721e5c8a088972426546ca4d91612a3a162c2f285610d061b8443a884902b2056c1a446318e86206431897a32c2a1e646b98cdc8c631d0c31889170e724824c2d83af017a54d46d6853b0bda152c263890d24be5c54458900a922f3414b8a8ce28c6318c4c2d82c7290e02f47dc810718c65c5462d46318c62025c671481997c65c545ea47699f723b1c03a93548eaf192c13783830c3a071445397330d011d1e083849b1f611d160e0824903c51d0e3b488190e8a09bca218a9d07525bcc3cc879f22aa228c3ab862f0cfa17cc30e8a3506fa1d1c3a18523151e140c54c94f10d36298c2b28a568e8b292405e97a524223ffc54e87990f36126cc2d91550ed629ec36685010a0e2a3c54c85230d32509438a874506d60c1451a82712cfd20663b48a85122e2a741d48819092e11444098a49285228d41d6826f0c5e0e0c4f081c5228611cc7078063234a02e469382030012185c493817a922f4824a21862f1ace29223b4ca97228e127454e8739075e4824c2d862f0b3e1b343b48a350706245c4f081c512323a0492d91c49233521c3ff8a63100a295a48bc49d149222ac50e47bd89461ef2470d133019922ce12481c1123d208e04b849f1045224e140815290af0e84083883981ce4ada3dec0750b72581a140c151050118c66828ce3094234144708be88c175bcc9fe80cc8b6345ecb794281850216c4318860b2886327c1d4814d0f3245541658b6b06fa141c64d94250a02323a305d443193e0ea40a6879f11461e743bd879922aa0b2c5b5837d18f201d424d939d019a090c0ec809329361d1c3a1862f0a46182c6478c9b095e1a6c6044631850216c45de80bd24221e648aa97a5193e3ffc24d8c790a02141c6478c9b0a461a64a12900b0e8a0cfc48b8b6b0c5e02a43e185fd818e3d822d8c2810b62510c64f83a9190a149c0978497102611440a6943316d650a43cc838f04da18bc8aa860b19365fe43f485fc8c1755ec63c808100ea3d1a2fecc090dee31122d8cc85055702f442b42818502326409785b1228e327c39c83b50c1617cc2fe8b6b071e0714054954f04160da415584848c170a042d88c990c16326c24e87bd0a02323c29186990c621d023decc9b1932127463c80750b7214243de8b6b04be19bcb0295968f7b553caa884d118121a6c892460ba28e327c1da849d290e045c62294ab0ec2041c31786470d9a3ee43b4860b100a549c5b58623181202a49d045b19932321429385fb0b62326c3de94970e821fa419d86991812053464784af0f32024caeb47bd894218c64498865288a2bea2d8cc85050232648a38c9f290e3114a5592130c5e5e822d7c25500ea128c41c428199322ef412a83a50502321490895d9093a18dc3ce80930eda2194248866b089e17cc2404281977a585464f82550942528c5b5838f1166024c0a280e30502326ca438117188a02f4aca428181d6095429384a10bf622cc04983a5130a246464784af18120de418f869b0fd2455c8ac919d1116224c2d785b10c620d1c140827f0f2e1ef43bd82131092051c06887ad24e5246634c87412d02222a165c26d059524561cb8bb2842f576c10b4819af062064a1747ff84d61ffa488d54b2c9e2e12486cd012e7e30b2485cb952a92) (q (ReplayFast.packedGroup 6 0xa3240ccd05285a318a260c4c115f6099464c44ad895a2e62404c809156e097c593480984ca09645c947bd95da2ca436c8b2c8ee30dcc44694e08eb32d1c1288b6a8e87096c12f8c988def2dac1338b928dcf1b9c5de826717c51b9e128825519311b8605692468b171b8434d858a8dc3309434c8c2e8c630e6448a458b8d3e33c2256cb950db22d7a247d39709050d260de96ec85af079c0f8836882c759ccb2740f181e2026404b8a3481e32e1404a8a848097012c07881630c62340c2478be72886342c16b8c9d04b62e5c1658a9b06e2235a16bc6311a06123c5f394431a16090c0a88a9b2de61e643be82d70dce0e0c0e2861d114e14ec4f082050d0219f404980a70ba64f549e497310b2a04e41f282a519e61c0c25642d78c961d5c6188b9701ca0ddc1484163809603c416b8163193a0d2468194431a160e748a583c32d820dc45cb82cb15350d2602583490096058c64e86e1093a162a0b1c04b05ae058c13794431a165bcc3cf88a321963f84a4d84890c5e43146df867e8b17141ca438cc518ce01d4b35416380960b5c68181630693451c68541638e724824c2d81510c5e058c54d8b97093a025489b87712b9d0b5e0258be7118e0b5c02586f685af012c64e804b17ce231c02580f117ce482431782171a0602f4426858b172d085e05e8348828f0b5c0a386cd0f3a1e5c3ae87c10fba18bc10b42d787360c3408381470f3a1e6c3cb87c10fa21f7416b45b1892e16c2078c04b01e232743a1826116551d0e02580f1193a1d0c3ac8d0b0096378c595475987363384ad28a9b2886340c3ac8b97013257623acc739025e0e6c1668c6722d23624618474397ce231c37bc2cd18ce521c370cd070b8b0c946f440f1809633840788d0b0b8a090c41d81511536025c29486e10dcf2e5c12c8b2a8dc30eb48a189e12e5205fc182878b027a50ac19e8c310eb2159463345c5809633840788d0b10760eb40a88a9b012e1714681826f1c82390c7bf80b1070607144f0914305c620da2e2c04b19c203c468581511536025c25085b081e3012c904862f02a22a6c07885c52886340c318c265165517160258be7091f093c59540f1812e03c45f394431a0621cc19d95d882c70e0c4f0826b038a390492d883681e3025cb4e9670816f0204b08404b82c603c402585c50736123c12d80b68c4f02047a345f784b60e6c05b448f9732123c3ee87970bc917161b985c504b6453a2e2d44306e645445c9448fad2e096c1308ab685570c9418c8c2e82c7012c0788163055622221eac73b23d50aae1cd8373059613048a64163809603c41dc816302a609b4155839b025e0e3c1ea91d50fba262442e832502b2342437b8c2e87ab376c1308b15071e04bc1cd852723aa1f7444583d510ba5e442f985071a4e024c247862d15b9123e6288497091d058e1cd81630983099c1308b268557510c1b982ab1bb6099c680839b05010aae1b994870736058c13388db18c503c602580f104662d1c1cd80bd055605342e28797131a2fa2078c0f10096130430e839b017a08cc155814d0f2e1e7c3ee88a30b8a2fa4a4d96970c5e090c33e45c58a0e521c5e481170e8e2eca260c04b06e608cc8a88be2869312747ff40f181e2012a075c0eb109103c6078823305570e6c1b98be5050305341928960846735fcab14159864a0c3463240f186e60e6c1558bd504a2275c671948718b60d24186957280970a04449874302b2012c078826f288608cc26085070b8913063ab84c08467012c078944304de05643a1853b046617162e2878b0f2e1b842b296f30c611716aa585c517321594414423382b2012c078826f0a76510c1d6874306fe14ac32585c50f161e543cb88970dc20cb4bab834d069e17dc2e880810c4e19f431f85950b1a1b9cbb389950466019c6dd8769a6720452313c9ef0c1208f4c3d82fc8bef1a042f9860910111796b798b988b8b14aca15954b16a916be454867e8a7709bc1c1861d038a1d5c33e8681040a190c2b885de81e30564025874301e214ec28080bd0b1616bcaa5878b0f2e484440c961d17b916be5ca961d171d162e7ff82710c3a1a047f092710ac30324763453b81e2162c29d80bd0ac23ffc3cc877d2a96126c5bc453b84e2187433e86810b2e194c29d85de8b1703c4904985b017a17142c58fff1ff216bc7f080c701923d84763982525d116be33a83d101024014b1084251611162e366838304e21874b3f8681060a16b4bee8d530f3221f438b881881e3141c2c580f10ac21e643cf877d1146552c5a3942f173103c605e838304e21874271867d0d02045c2cb86530826064404085ed226201b46dd8205014e0284b9893d301e2008a2c5d85b290e0b1c05e80810ed1012e3a1804b0bca162c20e85010c4e16bc9048649093a3ffc90093f5045608cc83190cb215e041c1329295262244622c5c5e50f7a330448685f700ea4824c2d86490936209c5c9858b2a95209e1c083ad038a3a0448047bd8bca209caa4920930b618bc324884512162de43de8265156d211600283ad0706278413581c510ae496ca02884490af0014abb87050bb21a341b488458052210672086651d1917de680890d1a0a0e04a788c630bee16ea413c82709830e0c13591930f321b84b938d092e7e13022d7d1470b5d18c6684973f1865189e680961d19dd179628386310bca) (ReplayFast.packedGroup 6 0x17f47f0481f8312207c4ce836891e309ac0e2838311e125ae0148d6112cb17cca96481f8516062c40f496384ca093c5f544b1896238aa2f1c53d0bc506f60dc81bd1e21258618a831f15a5257e22986528ea33f148af875092ab18c40a08937821e34aa43bc8770405044e93b80ad022523c642c88f104090826b99820891332264c0081b7126d044ebb0811292a3427c866819d20f923de39d8611003901ee844807b1e3e066c850407b8362613200fc01f00f6069c0d99072869323dc1a48f2b035242a203dc07b211925361bc8a58929709ac0e28383289221624a1d3890405246e29c93748f5304c43d4460180e641dc300891b1dd924de0cf8f02904f0eb41c1847313b6209c8cc9197256a1552413c3ad038a5b2c2398013104d24c6101892b1cc524b6b3292ee925708242bb8202925302f47ff492387aa184248fc18902224be248ecc4318820fa461f49198cfe19f42e585f8922f0e248b846f38de61d7248ac26704a2098456549118d325a32486c6fb05fd242e1c884b10e9a18848d948f18086492a474d7ab11bd159e2b380a1004523869e994630415237e39c81c5124522d61cd924c91333c7c85081a1217121f645a887d1132312246ad5350ec522d643e88b4919704440878022916b0c9418c8c0091630c346384899863e2fda44ac895181a329c34f8c92912b32546078699180d224e57f831515c90a361468545032921f618a88b490530a0c18146118c4618441d345678ace008a408c08100d90d261a488f68fcb111424244cb88fe132c24047bf84c2093c5e147598002583a2ead1090d42253488145cf8b9e17541d34743810236ea2eec5dd210d1cc6a6789c28acf159c9a346f7a39a4fc48cd404f8ad2013a373c03b0b211b0e0808023013a1642359c019096650321dbc2cb076d18c604e88b08c43188436345e58512244a2d8c1c504da080a260c5f913bd057e0af9072897b0b8c1ea859504710e56009800702010aae0a880908543047480f415984ea3f82078c5950cf902460258091185603c209fc49f027d03c60a9804b012250dc078815905560a841cd84bd098205343cb87dd279a0e5466f4529831623a2260c5e5172a1e5c3ee93cc897b338c5cc8099092e4902155c04b012250dca218759017a0e4c490815901e2210c30394b7025e1cdc25e82ab06663f54339875d0d861f94a6144bd809602444218607296e1504320875d0b32012ca1b944308df09cc33f4037806e12f20acc0f100960244a1b8159054309843a1415980964f5ca1b8159122e0a8421a8c1f072b02642d842a18736179448a8b5481e3012c0488393286e32145b5809901e220a457d40f1892e16c492083950e62327a048c04b012203c4150839b029a1e5c3ee846f152e0dc48d686f7078511be150804b012203c41cd814d0f2e1f742378d01064a53ec1db8b9288df4f5c8d68c2d086a2e4a1a0c31901ca577a18dc0952bb10a8607882a10122012c8d6831b2c26274218dc89314690a86078804b04ce0a84048831b07360d048a588ca868346b4025431b8736141c42185f329764f5c133889912150a86078826700960e4c0488dd1235a02f4acf4159872637449eb86b281e3054c64c80f1228e327a078c04b072632640488dd1235a2ef43f58b6a8123012c46a809101e233746808451092e056454b80972b9214a43c8877d0ef620443ef8d8708de2f8c2f982a11abe3412150cdd129561d2c1c683910c92191c6168b930a6a0c6ca7d8cef06821efa0accd01064a056468284c1308505661c98dd10dce23845f140f182a603c40ac914719c50566078809111aa235c13385c51a1103c6025839311aa099c0488dd1296e248442180bd1fc25e4c2c888bf02b23fc2048c8d5009602449eb8c2d06da0e6c0a687970fba0c6426083bc8123012c9eb88d504ce243444a809110fa4f5c44a826701e20d0c1a0839d153a30ccae480e506321e443c787b90f96078c1508b990d225172078c89504ce5d943184091809623544868267290e024462d839701e1024602588d5121a0244446948727ae225446f9487112a099c48897a891bf099c1a1839714c62d7cae495b303c502469eb889504ce024443e82672eca23c454e4631953a237c6194091a90e099c9eb8631112a2444048490d91aa099c0258393108617cc4868dd11232338c24e9478923323540258393121a374442185f327ae099ca5789178736053461989158f2e0db418c915c921b02f446a826712191ace1cd948712221acc1b68091877a02443ee46b392222e9c3598bfc92230c3418c8bfc921b09e47f0490b986633d4663836d063203a41de958f1bf9238668083250726248463186b38732041c0a340f1a7ae307c54283711baa039418c8525077a33543ef86b30efa5174078813691bf14a46ea48d58096326464288d511ae327c6e894ab06d60e4c317887314e1235eb7986332f4123565de8c99100e32121ecc31901d20f62465d6c1078a0c945ca48c7864a24f2459c289253922c60518022912b0dc41b68a5691270dbc8a8488daf5a1d3ca8186450dd260da43ed13d19c51b8e371864490bb03a409441e3813217fc0f148578c6e4992424c073063a04aa422c6210c1e0e9a41dd69b128920de64f97f9188920a6130825916d51d0e55b825b15f51bde3a186f68eb3232c3ac4827a332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19241b34923838a09ac1c188592db6248a532c1c504d6299264ac2491099323e0848c3515be3216a6c8c69adc226e2633d2132ab6312a632cffd1f62136c7fb4c4584aa097c1328aa89867033c9fe81489863016c08a49ef9ff606cc7f3431793de0c5a617c26d233529a6511818114d10c261a6983083030c241d2818085730ae465486db189530ae51d8a5d02ce288a612c6410cfd307ebad8caa981f1c642f997cc906f1d4c41b49ffa7ba27fa106c3b1041921b61c0886c8573135c15c4845871e2112472c4a111c90d164768344981b1494b2f44dd8c2a137216bc00105ad274e29189d294c30e6c60645e5826217920e3c0a1038d209e1358826920b241407f4845825e2112488c52312211ace09886b2893312643ae49bb8e7635d22bcd8390af20fea18bc9bb14c1095e18b8256981b0ea41d28bc28bd317a4460482f849220ba604c8430a83181c2a0497584c2096c506453f8a7e25d4795453f8a7e5c4c843453f836214fc8464bfda36e564a5fdc0612db91b4e09986d28d6f1adc0e5890097d353ac33c41bd837a431c0db8f4093df025c4f74be7adf216425f2c3b1031220a25f1c18b10512f76015816c93832654b6b49518dae2bca3f2c7e50bc123ee4a888fb13812f5623c8678907b17ec41e48fb91f625425ddd5931776562a5dec7a901f92ece9ed8bb296c744ac88d84db20cd261e12d8ab89263261c4989646930f43344c38f1885430a845b14bbbaffa564a5d9c049058903c64b0854909ba03c25aac6d716a9003e007893e8e1314f429c870880db38340364ba7af4a2a8a5cbc24924c92e5633e867f0b9615225c7c5492261110ebd28ca8830f110c0c34857871a57320f7c1ef03da1212125c24b10ad0a866c882a0970b13e49c7909696d7017400f4b639dd63cac08f8eda96bf03dca00834896bb17cc48b49e793ce57ea07cc0f926f920de15c88368927124c5174b558e1612b436d8b62838f071c9a34b4781c6553a467c39b1a951f4e3e99406829f0e940a742d583523eea0c0c27f0302555408682d487f3121424083f9119d2cb678f8f2108563c6a595c34d26a1298e03481149413035c91e4a058b3e0e9a4ffd7e914c527961d486d709c1217650491d689a70d346ef43a38746042c42e448d891a27fc269412981ca04a450289e4965316d49b6486d86520a0cbfe85db2caa166443643e187c248a2502ca050f011dce19e877295bb004c003961a8297052c3cb87dd308127ae18c917913d526de95a89b682fb0e4ca41817c8a6b5d441e044d3891a134c29a861315ba154257dd4c323d92b76314937892df1b5ca119172898317442ca44bd84e225940e283ad070612f44b786e11c1e25b432184c0939f273caaa4a9b8ba2185c3404a998c5e1e32547c62929f92a2ebd993249493292420948d1afd247ec34048178c82205a1a2c34511a12a1636f8dca94cb11cc7078a6494e30a0c16242a9ae8e527c2b983870e6e0eb413581c513c225944898d7502a20aa46d486e114cb5ecc4a5483b8db220ea531d3db0415295e19c89bf066d292667f8a088bcb07141d885e4941316848e6823a940f43847c6846321e527964f2942a940b142c8b249ff8a72190400649f98f2e60aa4fad5e10d69279e4f3878a93e317cc3a249ef812a2d72460c32b118127ae18c836d0779279e415917293cb0394b5d49e38d9205124eec407187d276608586df22e5253e0848311129d275e17d828902291ad61c686b525a60cac14196a890bb57d442e49d5869e0f4a4e9c69f2f19273e3cf88a32da1272e194937c937301ccb42491f867639ea372c1e713711b4e0e589be84af0db412b81672e120d1c14e46cba4a25d4c080462d8f5204021b3c18b0db90ae6bfc86d7189105ce31683670d95043e37883b1025e0e2c19586d305061b944d8891f256a0e9c087864f2d6a05cc01182bf03960ae246dc39b11b5271e03996a490bb0c2c42e45798aea15e4c2349b384b226ca4dfc3b1247d26f697a96f09377026451549618c8625824dbc8430b6a150240fc001103d26c619593a68d970cac39445b38b660c7436545b1820e0e844c944bd838a16c4b6d892b000212f24d6c107062a35a24d4ccbd2e32306a4d3c3d11fe125361bf894c9217242c22b49a387a203da4b0c5cd0cfd23be18f88ee925f04e45a2490b8bde0da247bc38f11ed1d460248750895712ac48541e384be078a0e9c57703a501fe03f8d928eb30c9c4b042b985721d623eac55f0fa9131e1d584c687470e8c49742ed85da472221ec43d26991c6e38d8d7c934309acb6646d387621b4a183c3072f951a962ae86a493370e6c6d2401d803a55aa497c10b125d1ca61c4872893330dc453f499786e60dc4545499381ca4ada4c8d7a5177515061c685410e99098e1319546931f071c0e484568c070c34301498d8732091cb6043bf86de0efa0bec17d008e010c2c846e780721b9a40fc1c5103d259601489652db5262e90a8d3a930f06d483e4985a3c254ec102498387c21762498c1bb035a423247bd54f015224c2171c1c5031623dc1714943838a59940e2892d1285211639b884510852606332912092ff18dc68742a18542415a4bcc3f7089925de5f5863b1a1d25d629f8f4c908b35d44224973803a0e0c69049719f7a3f6c0ce8fc892df0eac1ea45619ffe15847f045fd9ffe) (ReplayFast.packedGroup 6 0x1f1e19a80e915211ebe36b839d28e51e8e1d5828307021cdca4f85652e92486c13a47739c0e131a3b7cbcb04a231ea3afd0cf2f6e43323a3c8370572327a38bd0d10cce448a243c48709bd1c2690492fd30b519b69eb94bb020117a619582830fba17a43ef44ef87526112168d4130ee621ea0a7c889145a053c51b84ef14721c2451e92090c5e0b4451785b909461c5c44188650ebe19b238bd85b0d9a1d1c38b475f84ca28323a3c32714190b462778a39111228b43848a3d0a6628ecc2d86cd09f6140451a8a33021245cc4169155284a0cec1684709911228b40a79147146d13be4448a2d029e28dc27791471479192e1d4963689df2224516823f0c9628d2183c107060d0b4627082d10d9a53f45154493863203a4464414f89de124c0a784ef89ee1d7c277414f8a06053a325d4871456484c3cd91af021a616c36691730a0628ca249c153146a536451c879f11461e743b6814f2e9a28f490485010c5e124a0a7c64b029e28e2325ca3514661c244f28a3c829f28cc27e8a35029e192c513414f82121d1c51e985b0d9a053c8b94747af461e6c8d787850752135c08484e113b21b3451586cf1452212450646cf87560cb41c082830d9e27049dd44ef944e28ccbd28a3d0e1213bc51a464b9466510c3af8a3d146a1d1c51885210c96279451c464ba88628f41d4826f0c9628a407483a314565e6c6ca8a3a8e8f510c51e83a90ebe28d41378a33307228ec3a385231472192c6cb8a288ebf13dc3b7875f09fa28e23b7c4f7146609bc51884fb11a228bc03a83e9093e3cbc5458ff28e8f1c2c519873f0d3220943a3475f94661c2cc1c8a3b0d3213bc513826f288628f4a7887479456159451480ff0d8a5242277c4ef2f4a28f2277c20f09f628bcc2d921509de02f43a38a2a8e13616c36694431aaa289a349c4a12cc119960a8924e86bf0544522434386861dba18bc5392d9d0ace07286bf066909a603786930d450816855904109b642da07dc31706a20eb41e98317005217cc1b1813106a20eb410783b906be07444b296db040a029cb6a93ab133a1e8c030806300ca03ec3ff817105661c246dc8dbd1b86347c0d093f90f5e1f1c13486550cca48a46e247099a9e04746f346b9805258f46a78841309103eeb6d80a7005217cc1b18351040a04c40978519041e5cd49cb817b01f62f8c26a85570b1e00a46dc8dbd1b8a347c3328d3511b90d7e09980b9062e04bcc128d60862f09ac1379305234a088c1358c0b075a08ac610831706a204bc1af806115ba368c90487090e061ae4ac94317956e14741a8812f06be47a43af8a1d1c9217cc5798007137a34949c9848300e634c468b8311062d2bce4438ba8943b04c4b4a8a1d156f0d44097835f302528765798d7b156e02540978a132a32287255bcaad2a322ada579c12f157e28946ad8af29843302c1358351025e0d7c8d284f715b9302e137826b04460d7c09983ad18164c148c082f8981709bc1359305026204bc8d297b3111e016407d82a097c7380c5f1800713392ffe5748b1305a22c625f1ce032e5e54346a08d29034634b25d4cd25273e381a5abc36100020af256fcfbf07a23ef252cc38304e2572a4a6c2552f4d25062b785750d011126224803f080122ee1d886fd17c520e643194e28df70a0c2b283ab06521bf417d818b04e9123e0848838866b0cd44a0815286cf0e9488a95ab172d0cd64a08c0b187214cc61b894d241218bcc2d8a5910e630842478ba90df61e643be82dd012614cc61b88bb15be01ccb918b57070627840e2836712561b8c19a46fba42653645ff86fb185922ee121826b16ae22ec56f448f981630e4904862f128214cc61b894d14b221cc610985b0b3e083c9089535257a1e6422985ed0efa552c16e8b5701260e0c247820a9817323c61a83a9128229640a687990efa302c0738503184d323e1d4894114b205343cc877d1816039c61384f70e16323c6164c0bac92594c61b8c21235a2d5c148c37b052125066958c35128230e41d4814d0f2e1f740a88c0b06462b7a695c4fd185a34ac0a88c0a9a57250461c83a926761e5c3ee954d15bd25060a88c0b12820e4c6e8892117522ffc0a3c30d020e0e6c1288146928305446058d2b186a521c5ff830d020e30dc1b9839b1a9630b4a5889411751352e6a58c2702a2302c6958c35290e2ffc1868c3706e60e6c67084e11752340e3668d029a9734ac2818c349a5705446058c3706e60c94ad094e1185a1f7490a879724262ffa02dc06900b61132173c39d05cd20d60e297752315053e41a87a1029d04a618f81289a435bf492a43658b2a0d9411e4d0b89c2061438791a89a0f15ac99a473d8e761cf41d341a5a1323c540d290bc849b0dcc12683212e79341612882cc8dc71b8c681c3b50ec11b8e37194aa83b315c42ed41d786964e520eac24303aa075c0ec8f769a033c3485c80c51ef933d67f380c91d7533ce6798b230d362b6a679c6990d3a2b8a104c671041133c609794b71086530c42786870aa1338e1bc873304fe5ab4aaa4ce184a20e64ab9921099bf1484aaf4c9b8c76326a66ac243232532761338b328c4b1e5c2e4413b82760bfa1dbc0a9076e189442c45f9838a0ec41ea859504da07141d883d5185e062c40f85f90409326e3198bbe993329fcbcc8a809247094c1f54649821202421b3c3af1246)) (q (ReplayFast.packedGroup 6 0x1d4e0a3829e8dd75efc53e436787360dcc32a918922990a7e4b48c3f053e315c2998c5906ce297c1d486eb16b60dec3a98c5330725754626475386ce297c3758b5b012a25a461f829f18ae14cc62c83a904be5762375c969187e0a7c62b836714be50dc8d68c53189a0aa44728bb086cf25a40a88c3e853f25a461f829f02a2297a14fc969187e14ac5158bb1053e2d6caa5878b0f2e5e8c1b38d7918b10a7e5158bb112d230fc14f87532f46058cb0a8799189a314c3be861d04e20b7433e86810126165c6b0945f0e62194a14fc969187e28ac5d8829f18aa3164c2d86eb30b61b341d284e10a06313a14fc37f12d230fc41f8c4d1cf61e2c3ca8797112e24ec629921117620eb4137896b22fe0a7c3d58bf916b617cc0e28972907f25a461f8a2918b24824317883f16b628ac5d88a2d04e2187405e8681242249c43cc8dc71b7528b6515821718a528ae4b48c3f14523164904862f107e2d6c1c1944304d6314c24e91930eee22b4573483f8a56552c1b387951762225ca21883f18a528a62958969187e0ea40a697a50f322ec43be9727222a2d6a4b4c39b12d2315c5148c550772489c8a5898892d325a45148c5492d30ee49138a2b16b650dc4b48c529457096c1dc92271bd128a6514832115cd28a65158bf927ae315c1b98a2894570db4514c9ab09fa31424ccd4f113321022513cc3f29e231f250ec66922510ff627b83fc90ab04d43ec96491835069e97381a710a9283686090f30cd243ea504d729111526ee13583832e6a4dbc2b589ba830f0a0c1d5818693970e044e549b780ca4d7a2c5c58b141226dc34f8151154a0ddcafd878b0f2e48445f894432de6344a4dbca09136e05445494a09912a0e6c6c4858a936f33ec2c5852b28561e2c3cb89b72de633f24dbc58b19f614aca15878b0f2e510c9088be08b17162c61d889506e6453c13089b48b17162c61d89b71876162c6148a09175648443cc81510efa541452d4a0982a2510c52d9727187926de6148b59136e28245d581512886296c61e88632bf52826a608249187a35e4426458b98760cd45048a5b06fe30a4afd878b0f2e451ca6c9213187a162c90a8c009413054444a8c3b06e6454419a469d866a1a74686869f19ed246654d85951231023e047836893830e4ca7788ed072a2f9a3c9c09503821e4a151c1b5054508b61ae822c937b09b48e049bbacaa1b7238bcd0f285a31aa32cc7170cb6196486444ad96aa12b24daccf313762cd24cfc1070212316a3fbc53d1a311a7634d869d19f113be39e87f6832f14ac277415f936a267c0d089a482bb057cb31819702b926ee39f8cf316421a7c57049b786f20df45ac41d583aa515a4cec59f0dfa5b6492a496583a223cc04a8a768f8f15a40b646a3940240ca34ac33501ca1f1a134c2690d461a5479b4951a1b2438c2118f1e8c431d348d989bb0c41253e1c797809293021c011494387a23b3a479c0970132053a0afc15f213d183630f860c91d7201c526444388862f0246ed0671e9a047481848d586420c9c6504663a4a6235487e866321ed235692988d50cba43d246ac65924a5224e311888285ab0b5475f8fcf03363f0a16ac2d51d6e067475a42d5836a0b522f5c5eb0901220e1fa848490f74bcc9b4850728292126220934887b30f6464d8ca490832b0cbd28b0287c70f8c44948019052200241cc38914e120de1628283066d1a862678a088d130cdc6b683388bab11142f040178d121754350801681f30e240b780f8906b1b6c4a8482d86420c9c1888c4888c7437487584631f110fb61f68321062231021f1c32506420c3457842bd857a0f8c19b48258c662fca36ac6330c6e2f6a344c5d50d1210b420f8f3a8d133cc4213910487b3326c31b8bc285e70bcca4542c78a725ffa038c2c70d1233949eb8ce700e2321c1ec8cdd022633a41d48151150e123c2818cd68d130f6466e81132c9633a21ecc4fb09fa32c4672807507b2317418a963287b30f640388c8709ee0b1c66b811319d205445438839170e0aa43d18b1687b313f467284f719ae339c0388c8702a2587454342c780e2321c16381050212041c66e8c5d07560f646739747293e15cc27e84f712921b1c15484ab0d0a1a2427a93b706050f66163810919ba0f6427e8ce487b301c4643833502a25cfc54342c7866a044c6748071190e054454383a92dea03941bb89930f32339c3be95fb19ae5e64672831f235213dc66e4129863e46a2089c071190e0544543985b0d9a14cc6738113066a5c743c587cf0776317490a948719ba33940848128822701c4643838102a22a1c2998ce7075e48241638bd7162e01ccb918b8708e209ac62e8943106a041c08986e11d650b1e0388c8730b60ebc10783d919ca0cbc11f9487058e337462e8b172c02253a1ecc6d500e2321cc2d86cd241218bc1ec916318b91b561278b1687b30e9490a8cdd267604246348b1680e301c466e982b0f2e1f74aa68b1680e313dc9848a87025e335c27e8ce5064a209462e882d19d20e74be98ce70e6e0e4c49e8bd7076201c419a828322d226da038c39d064a03a41b6974f0d3a507c1ec88f311d61f8436a807300e21daca6e8718905b209490a8c5c904b13f46728cd726122a1c4308ce7072620b46748dd1104920b627e94f119c920960a38bd686830dc41a041c986ae07140e488d50ec1) (q (ReplayFast.packedGroup 6 0x1f5c227860701c64df416093d30d221d2425f85f308ba11f465b46078c0e232231cc34119a60a7c30dc37311b5155612e83cd82a200821a0d3d7183a124c2aa425d8b02331c30d8cd3016e4f5c6668c1d01ca0ddc12e8cbf2bf60f343c8878f0d221ee43e5974728ba1d2c6408b810be6095c588425da7ae30741bb80e52f325194ba18c81170217cc12e8095026e200c1a0461b8b02331c1bf8109162201cc3098503197d184e07396892bf5181e1908b108b03331c6688109190a2c422bcd6af0f0115560a88c808aa733341d1c247196d069e1dc81a701210ab61b9890e834f0e74a2588a50fce0c8a06eca4f14d2297205bc0b701ba1cacba3417d816222347b6413f882a004400988f881bb054c05b80dd27ae054419840b78a06141c05b83db0af2054a05bc0dd0caa13f408b8507010250dc9eb85550e6e1c2c09f80911a5e054c0978393296e05f42a987270b02205c33f82730c260ab48ed80b70c0e0e8c03a90891e062cb47a08ee30abe069a309c27302fa0e4c09780810e6e16446d5981b27c6476c05b83a30c0f0a7c57a8b11150a2b5a1d1c49f00ea0fb4596413f81ba140c28384fd286e4f5c299949f2e8e60e4a44872702a2045c04080b101fe181c00b920b016e04fc58e8ad916262c541d18ae88c0f03fc058811726aa1f644468f62827f163c09f8109020e2bb22c6c31d06222fda09fcd4d202104ee595813a81bb201430c861b01ba155430986070b1a27d42a985cb027e1644c0d89c1296e054427e872b022a18e209fc9f5100a186c06e86130c0e154c2e589c102a216342aa813f09fa495431cc67f05fe13fe0c58272827f201406e8613296e1a9c43340dd8a0627d407f88050c26181c27f86190c36140c2c689f50c7253b4058850709fa5fa4040813f2f360f2c06e8017111a1f647b640dda76e0bfc17d806901ba045231cc89104de054a27fc8050c0e186c30c9533112104febf4872f0be6522404080b101fe04fc27f858f1ed23b3c03a888c89ff02c403980b70c723aac90584ff111904fe09f8321063a300c5298c051046301a09fc13f15b2284456d882315ad04fe18c8af5142a2abc57b813f15f12016a4f884302a515562aa86710e4e1d2a2aacd23100a1554339949f286e09ca358cc75195a304c2498cae8aab13f428386a70d624cfc39588050a0650dc9eb8d370d020e9c2aa86192fd2205c5c288c5158a2c44582888515612316040801691235e6c0a9488d92ca539a402c6b112b1091e402888d0736006c46b8cd303b600848b38246911b2014133888d06320c849eb8ad6911b0e6c1dc83c5107f1f743cb933b105f13f404845bf8736099c2df48058736099c37185bf864a16fa38ac39b07720c942a397d3012213dc65d46eb8dc60e6c192893d12122f2a371c6e30dd63324659839b0036333c6e98021072624846689615179a0ee438a85c716f91c561d88393025e00140e28a57108a1784586808103160d22375ccb30dd63344a2183b3179a1d8c228849715311bae3758ccf286e17dc5be46eb9b02098458646e3853e1b8c5e682cd04ce096c6648b7d288650dc6688d49199d1b8e682829e85472d04a1b8bce84a72f141b88d98848f575465a42318e7e076a109d487053e13f4155810b0a060c3408b8231042635744628e271f5508c61b984fd0556521c14f830d0772233cbf5824328861b8c8c480a9038a0e3c49541db89fa0aac2819487053e0c340ed8213a90e0a7c1cb8cbd028e13846818bce83b70dcc4d5402180422a041188a830a6629ac0ed825314fa50dc0a79443048e290a0edc21314fe08c45419487053e0084540853314d64f5c52a830703b6290ca588a7a84a70084540853314d6084c53f825d04a628bc4468a4284630084540821314fe4f5c52a888914d632643ec82310f361e144838a168463084c53f85c909fa29ea109c70b042629f450b85e12901084e109815300422a04a1b814f307202c44b28a1701020c9c0398ea907a23aaa109c0211502084c53e9437029e096450b421384ca285a010c6eb14d60a8c53d8021053e585c541985b0d9a48242cf83af021a045c4028de714aa0e047dc8213120208c405e4213aa4e256a010c2a314f600143758a6b07561c5453f9487065a2a0c1d485c90f3a1e7c3e088a30eaa1b34417975704260a0c52a80210a0629e2109c24305f60bf40bf8067022a04c41b491db037e084c521482f8dd629ac38a8a7f065a0a8c53d8109290e2a0c1d485c90f3e228c3aa86cd24de18bc1d5834d06d60d3c1e7838305f60bf40a78067105e0454521801929c91c561518a7b021253643cd87851372285a151c6eb14d613f427b8a7f14f2148c38a829f242a2a0c15196a70fd228bc52a84712f4a290a38ac4f714f213f453f86eb14d653c41d0810715060b44366985a85a30c5434c82d10e290a8e27e8a7f29e20a7c27b8a790d321bac535889122aa20fc3c287cb0ed616ec1828a550fb21c6450b8379054604b241fc6eb14d613f453f94f1053e0eac27b8a7911164554a0385bb04fa295418f975e8dd71bac41f8a8311a60e5c90a829e91a7234c521883f15061bac3a9d2150ea5234e41f8a830dd6510ca588a7d14fe099c48884f714f120fe6c08261142d1bae39f91670dd62a0c1ce972911a6285a375c6eb14f620fc2a38a7e907f510c52187aba90e) (ReplayFast.packedGroup 6 0xa7c5e78861061f13dc5e342538462091c3754233853e48540484113846205cc129829f061e32dc0899215046632d42468508861f57243be87df046204f4123846b086908ce12382331789094e1b88397046204f4187836704a20ef43ef877d2b92091c1294367846204f41878397048e36845e2423191120d9c12383c1179602dc1188bce87831eac1b3c17309fa0972191c24702e62f446698cbf07322442123c5f702e6091c5c0944316f60c8c5bf8dd106d64542191c73f06cd091e2499443076a203c1918021048e332c0ed87150279091e1da880f04ce5efc12382130b8a04f2123c24719690c8e24983b5101e510c1dc83c10122154cb0983228aa70e6c1b8838930561e643cb87dd13a20f0c66a8cca87830ed440794b1027a154cb09839b06e20014a7083c3128a0c141e04553a96204f4a2183230fbe1df48aa84f7140245844d4432393a20c8c19a449382e6124c6c68c1c892705cc0e2800507124c24010812f137e0a7c204861b19a510260b991ad286e154a1e0c2430e520a7a1b3cb7b06ce2dfa191c9c5116a04f4a43829e82e717dc0b996f30f2e1f74aa68ab084af138404841739bae095c1918c1b092600848b38d99179e05cc09e883b078105ce12b91470646332c24991671b322f3c1368dd7183605cc20444938646095c6eb8c1b000a04bcbd28bcf22d20a7c1668261161d0c8e6eb832315ae09846c0432386e610241dc8323004204bc00291692fd63602191c323053e180c1dc8323053e1f748a0941b01221de421bc4fd02790c8e1918389050610dc09e8a030fbe510418282ac886f0c8c1c48373000a0e741dc832b11821f7c1e182430e525faa191cdd7073a155456b42818c3a1a0212bc28106da0dbc39f832304ae50dc249425787720c8c048839d04ae512c44f87d105020dc4010812f06da0dbc19e8737228e52a449a82510b8e0a7a12bc25702790c8e1408371004204bc1b6836f0e6e451c12b8437027a231c14f85c7286e2d4c5a08c0911762ac4082832322925bd22e3cb7b066a45a45e5428184ae0e74140813c88bb091c5e24437a9e204f2204c409053d0dd61ba909e849b592c60b409b849a026c22c84f7027a592c025845d286e0aa466096151791093609e94330dae093221ac32315890f36a87916887774504ba6824d89ee024204dc3bb0042534c3c887b90136093444e83a9027a5d343aa86d909ee0a7c02580910b76527c60b85f313662c221ddc24d0f320eea126c13d2de61df4a6980210f3e228cba6824c87771724126c4f70555056e2ff84a11a3904f60ad8cd1049a31f41dd802106e204f4bb28cc8827b093463e83bb00420dc40ad8cd10dc636645e683cd16fa50dc30e8ccf0a5604f4b7980930f321e5c32b87dd0ee230621e6c24d0bee31f21ddc15b19a20eec8a38cc88777056c668824d18fa1b8cbd285f7179a0b2c5be424d879a056c668824d199210d45be83a904e20eec667837f0a5604f4aea80931966229c30e8681090219f42cb895e886b0eec667837f0a56025409ec15b19a2218c09e43bb82a200840ad8cd10752093466487f116fa60e4659837b2ba909361268ccf0776056c66883a9235a2df412f8151063600821ddc151004209346678cb311ca2f341548b7d04be0dec3498073161909360ad8cd12c2a2f341269727079909365be95490799056e1dd8021049a056c65943bb849a05443718c7c82b71b8c63e92090a6618bc0ad8cce849b0eec63e955b0f2e1f7421a8ccf2f7e3324a218bcd049a2c3221ac3bb18fa556c3cb87dd073646b45be843529f6306421b9878877714cc1dd921329b20a7c2c0d21500950eee0a880210a66333cc2d86cd077630641d787390f321df4aa582dd16fa024c2c089a104d6591442c458182a200842998ccf0f321df416e80932a962df43ce877b017a160466482710e85160624e88ad16190eeeb8e878b0f2e1f3c1dd829f242a5364661455586e209848a643c1853e00148b4812f2612008212bc39d0772095c1b68319107e0f0225fcc75264231e21a6c80717710d06609971919590b3ea5b871d0eb9095e9eb80b7066a300c12b85c716a5095e8d68247182505ae9eb816b075201cc12b8c791806042418e864a84af01cc04093d7016e5e640d382570556330460b80ff04ca0c744a18ecc84af4cec08496870f35069e0a887d882d70c8412b816b034e0dcc4d58cc284af0c841d484bf069a0d049eb802106e221fc16789ab0fbe32e460b87b70f925d0ca3280e50be6095c5bc44bf86420dcc4c488db13560a7c1a080211ae217a460b434d864233144d5834122cd05ae0b581a7199d05ae190834102d600841b889ab108e33020b5c32107720ea41a094370042266422e837102d60a7ca9e89ab13361b3465781052b9a215c1a6834b30ad0d0619083b9012227b41a0449396fe2d4c9eb845d96f2592c5be4341825e0ea499d87970fba26243cf88a3289626aca0d836f053e0d045be8b7f0d6a2d4a1a0c3c5000a26241dc954d127a099c1a0916915ad0d065e78bcd016e1dba12eccc70b02097401083412976334c22e8c1d297e0a7c0a883a12aaa32043cb830d0fba5f9222eccc70aaa27b46404341998e32fc2aa8c810682124c60e4341998e160412e8021197e0d04669855519020dcc2919485094e0e2c31c8283065660ac3cc882122aa)))) (q (q (ReplayFast.packedGroup 6 0xf94357838106520a0cb5a80f90d7e15940988cb5016600840b58cd302e602545bf826b04e22f3cb0a8cca82e703e408686bf19a60ea4a42800102ca1594121832905060eac059802102e62dfc1bd8d7b098e06fc0ee87d30f6905ce6bd82d682630ca41c0811301660084a699653012e2dfc07186e5139613145ab84c7161e07cc09e83271ac903e6086856506520a0c1d58381022602cc010964905ba038c04983e513965ad4357878902e6223407c82d7010204cc09880232fb6346a0b9c0b30042044c16e809302e605aec2d857d0df20fe2086c0b30042044c08680e32c920a7c35f816b04621e6c3c284f7198a24cc281813c82d713dc05980210226043407196490d7e0a7c66992130f3e228c1d08381198a273c36f816b065e5a843198bcf2c06332a086c29f0742043427b86bf009655543cf88a30a0605ae12e944b0279043614f850309ee14cc0259555021a1e6c3e8985b0d9a1ce41c092970d5e0a1c34582c505821354bee830507a247849c982d9050202040b5817f0d724b5a0b5d85b2412167c1d7873907021abc14382c505825f741e882812db656fa089c1130a6605ac3c5879704665bcc60e4233822614cc3c787850f1645043be93d70d7e04f4119951b0b761b6414f4233827a02cc0108cbf1622039cb494231a426536414f92151989044e089878b0f2e05f6a6c804a822713dc089417389ee0972089c11302e61e443bd878b0f2e48445e39443197622e45834173816600840be817328e204f20bec173027a1e3c3c280b3004232f40739693161d044e0b9813d02d61df4059802102fa08c4b0e8113182908c60b9813d02d61df40898c1a82fb02cc01082f719a505ce3c5879702e6135c118417389fa012a0b5c78b0f2e05cc0be816b009608c6aaa85c9053e521c12e416b82fa05cc3c587970a6609742e4816b161105f60b9878f0f0a04f411882190a6609740be878b22821e5c2e4946d198108c63ca8897016645fc010421981660084662810911dd05ce0b984fd051e13dc0d3813d242a05f43c787850f160864118831f025a241cc244231816603fc0d3813d04621b143514231a282526c1d5949f2e8e530c2b986c70bb20a2c81894070cba197c1e890ca84330a3c0d3878f0f0a241c588417d843213dc0be873f009605cc3c58797046204f4a4385c904b908c605980212e3e05f210cc2190a1208640b9948704ba05f439f804b0c4a1e2a10cc4fd016600840be8795112e45fc09e417d851e1e3c3c28219034e05f44838b0e82fb0a3c05980ff034e50dcc1c817c843302cc010878f0f0a086405b813d063e0394c1c94372e8e02cc268812d111a02c47b58f6907a203247b342198f161e5c10c8cd3288648445e742198b92076e27b8cc482e70a4c14f4147812e5d2a089d4f103b502ce0a88113028e3204b79879f11461e6c8d78799075205cc15581090166451c8a2944b18f604f44768c7f0a0631dc2538d9d0916137a0b9c113028e3204059817316ca5bcc3cf88a328da31ec16597a5177105ce089817309ee31da0b9c0b3022605cc63d84fd027a051c4768c7f19022824b5341738226051c8a38c80828f044c10c8763022608643b0859f0c5e02cc09781732886051c5b2838f0152237c346861107f212149e99542828f044ca218c7b028e498c63f4173822608643b0862f016604bc5dc83a524221e743e08b9716ca0e3c054954f0c5e1ce426584532a6a187424284cf00924aa44708281037e0c02059c11302a231d40b98bb9092e11440598c8104322a643b140b388a2044c24b80b3177105ce0a8811302e631eca218c8118ea04bc1188b65286e31fc29396f30f321e848aa823302e6044c63d944319021cd427e84bf0a0631da119c11318fe320409e87e9000a289c8b48c028463044c0a8817318f6510c6408c7501325bcc3cc880d2ac231fc05b83932366026c2f98cdf18ed084eb4087b483b716ec14f41478226051a0b9c11302a231d41a6811302a231d40b98c81295618bc6e0881b0f42484ca6c823282e7054408988d718e9051e10c8d5c8227044c1238173028e2f440ed892319a5076e0b98147048e2f4408981db042646b45c0421387322634a91824a83b705cc0a383a30225051e444821303b604f4192893d028d084e089824704ce19541dc821303a20e4429b91ad23661d3414f85f30d222224122862f225e0c343f187e110ca1dac3358231027a094c189979303ea16443a888bf21c2281c2ee423182260ee49eb850309fa125435842138772054c08982470caa0ee413b82310426094e08982671aba09143ad90d507660a7c42194b70ae60d6439c83b9027a489c36d90c101220ccc45f82110d5a213c376929106e90916a5b86911aba0ecc1dc82cf0eba04f43669227048908c642194b70ae635741d9862b0b6a4b1424c82cf0eba139c2a541478226091c22e8147179e46b42fb8b40828f5efc089c247077208c409e81131112051c5e588ed064a2f3c1b9839b2b425f4c1878090828f08c4463813c822708c409e83b902260084192824702e60e6c129832304ba02442a3982b0f2e1f74a7d82a330561e743e0839b04a2051c670829f067e57bc45e4323827a0c941238173068a2f4465b82510646334c2048b8106de02641df87e30f7227c44214323827a1cfc27b8322868b091c1a292150ea6) (ReplayFast.packedGroup 6 0x1194039845d08ce2d34235964888bb09bc13881510b921e643be84650f3e228c3cd91af104204241d4814f149e5d34526848b148e599c4ec89d30d9a2904367845c89170ea42db8505084911ae2e4879f1146039c2338b452e9a140c5a544678f3a1dec1218095019511965678a0f2a962aa222eca3f175a552c59d444d84e209bc33244498102005a21bc419002d0c4e31f8312886b01dc3c14431817a3b1a217c3bd0cdd10b6266801688571a14502416380e22fac6878a9f02c63432066c097092e03343ba87770f2e1df4214c91f029909f6214827d04aa2b0a214c27d15f9107620e85c287e310741f843ef883a0fba010c42f0041109e24f8020884b126c010442389460082210c42d0041107e2158020881310a40104407884e00821fcc42500410fa6211802087c7108401043c1883e00821dfc43100410ef62dc8020875f5bcc633432f84da0cba0c3c329030d0e8e1368918872f19d443d43758742338a01bc425006d0d9e293883c86b319c468341d98b3a07621a6c35316ad0d162b7844886830db44f5432f8762207a0cec9a302b900de0ce803686471cf436843138e7a1fe2187c32106030c641868ad285ef0244299804a85b30c64a8b423f8e5a08fa167c06129650b162b895908583242c28f42bb9d763ad40cc8eb6854711ec6dd407580ea008214eccf51fa9030e68080c32fed0a2e00b93f10cfd07ae7f396751eb902ce4fe8393296e1c9c14e80b3087e166c2ec8c0919e207aa134c25b300d07ae21f859b028a0e548eb40b3853a52dc3938843072605444fe873704d213ec22582a301221a4491485db26ce2ca4b2a94c30eba0aec0f580b284fb098414541eb82ba03dc13c81eb14ad02ce2d68247016609f4a548b2f059a58545789169159909f659b982b064a5bec38c40b3993a0e742ed85430a8a2454133827d0166119a151c8430cee173460485b306723cac87980c9218109a614e821500420204134429f853e2acc12d8af6853f09641308b66853b52dc42183930e6e1344264884f028904de01085b30672020409b4293959a0954597428b84ca093c5df427d827245a42d94277a986475a12ecba71495094e412863512fd09362d4859d002d092e09b8020848f2bfc58189e515f1091667b80e7153d08ce46a8232847f112c2f0423395fa0c94597423188ca570a10ccfc510a60ffa109c407004107fe4a0840283bb2dbc5b989e516d1075e30a81d70a91076e4b091bc827b1c0c09e874704c2096c2568aba83af1cf4bc741a7896215220bfcf352216032486141739f16031c87840c38192030c7c2413da1e203247944139905a0f8a09bc951297a3c6c21390d68263031c7ae407780ee0082094c9410801044e034935e821b118c7c084611f09005e2268017004103e61f4802081671b5ca47409b8716278a043c38b26f9008601080b302a5008607c8533010e0434bcc8021235a13dc09440218166008408980f9293e17cc04d81370a66021c0988b5330720f245ba413786f60254109874482632decb0a8b80821b03e40438113016600840d39653052204341a0409b81f2021c08980b30042026c0d38291026204368d68b772e322d4a04dc0f90a66021c05980212f32043409880e5183a026c6094131822602cc010965305222f141548b74825304f4059802104ba0ea404d8c13195e0394094410d81f25e6409e8533010e044c0598021235a13dc12e83a9021a0394126410d816600841488b5302522de207cc1130166008407c813d021a0ddcb8e971901ca0c7c65e813701260a445bf838302622f3c1d6826b038a21646b0820302ca07fc13e829d0f9a1e1c27b82188263044c0598021021a5c74b8c8cbd01f204f418f80e5074a46a40ed410d810e02cc010811310aa03e409e84f7182e042404394d90f361e144dc8ad681f3021c08980b3004203e4281885481f3044c059802106ee5c74072813701f202545bf40f9822602cc010971d285614341c180f9053e521c271975719a6332c1358633179e12743c640f9816600840729858810f021c08980b3004203e4299810d197e039ca719653170246b465b410d87524f5c09e97470d5a527c08980b30042043407394e3027227944d6829f026260e48d6860d0df62de2098c0b3111a50dc15487a316165854562410d822602cc010810d195a534c5bb9437055232ecb0a8bc6821b4f5c09e97470d5a527cc1c91ad0c1a53c4b25829f0df632e207cc087022602cc01080f905ba024c086832f02625414b27954b195a2ddc4d08bc72c2a32ec47382710c3a075a098c087021a0cbc0598021022603e416e80932c92038c1c09505197e616c1d7920f0dd2593caa5895b195a2ddc3728611122e2384242410d8166008408980f92c92038c1c0810d053e0a0c19487892fa2616ca828cbe821b02cc010811301f2541408392130f361e144e38b0681f3044c0598021197a57ec07394e3067e0cec5bf80f9053e0434669985b0d9a1384662823f135a04f2086c11301660084afd833f29c62dfc07380f9053e0cec909879b235e276466289ad086d03e62388bcf0aca090c13896831995021e086832905060e0404389cb09a20afa043c10d0d7e03e42b282830756044c0598021010e04c4071829116fe0b5c0408b0f02d701cc6a740878002010c0f980ab0266021c2634131821a)) (q (ReplayFast.packedGroup 6 0x90c15f808102160cc406183018152054a085c2430502617c2cb810b0bbe0cdc457410b8486617c14085970102117427e8a9b01220c34085950f0601042e27e809100ea020422e82bf11420c4c0858ae5049e2eba189c72d1db90c3603a82bf04a20984a8783011582042c09589f90f010c0611a8312857f0fb418681390102090c03a84fd0122123422e8cff057e0e8c140819f06225c6c4ee8f00857f02041f6848d08ba04e4180830504862cfc1a9848b0a7a0a1cac98351057d122e5ca84c109150afe15f851508a612542e585d10e421a3c1d344958a3614541458e2b0d010afe09282be86a71c9c354848a857f0b0c15f845b06a6132a246c27d027213f404880750102090c109ca49084a084c79c43ed87da109c03a830d02720c0418280810a06600c246813909fa024418083050a06600c03a830d0102067c188891d1dfe4bec4ee8f2c89272344246c46515f10e8e09c830d15ca13f4048810b0102117403a8d4f1dd60e8c450430d84c2094412d8267061a543c5568ac115de0e8e09c83010712071403a8081048611747a383a3084e55e41f6823530bd0c06185826106010c2e2c68ae506162b52245c28b0cfe25042ca446b80de1172233cd8b04c2093c5e0425584be09545a5429392c60a4a232c0f91e5d05fe121817f08ca03241f4911688cb3cf41e08f4488bb090c2b0444d951e18f445e44318cfe1a04140933f2fd2005a1e5c35f28862cfa1e4d20b002d0e7e4da826111290e760e581c501550de634686fe84fb245413e4377988a0ddc5a4825915950dde124824f15710dd634e82671129065e38b81970dae31ba1afc35f04c2099412c8b6c86bf0d7c12f8267155d0d7e4c38afc865b20d457886df166d0bce022801685cf02dc121825b04a2098455a8ac91646286c73a8b2505ce024c75742d395d6098462142bb8576099c1308b1e857732441328af884ff014c169887884e30504b7e426f800e1002134c2e525c1073e19281cf171a37a41338269288601c20e7c39d22960c944bd8ab283831fdc5fe41978db61c5a0c3c7dd131106068c195fc82c325048cb40dd81ba13ec040826f00ea10c206ec1613072012c0a88243021253643ce877b01ba045c1e783d107960604049844d0196360c7d58075024614047cd804125922ef20c0c26f02c260e4025810901ba045c138835f1f623d640628eb31a8e02047e3956d0882111c2258fa71f5e3eb401b8fb281bb0584c1c804b29b21e743bd87990efa054406e827104de090c0cb81c101266094065818700e606020e0c19702c260e402594d90f361e143cc877d0212054406e827104de0f4405e8fb11eb23eac06281271d66038c6a380811f8e272c225818103663eca0cbc1613072012ca6c87990efa054406e827104de26540be83cf07a2226c9978d1b032e146c0e784c705e65dac0c080730575065e0b083d102a20374c1c8271024a120423f86770d42588c4e5818194222aacaa58ae282fb2654c12876882cf045c4ca925512a504969c9886a81cb4bc423f40dd87a209bc05e8161307205f4025812501ca0374138826f0302065c0b383c91695065e5668abb09860544510418182c260e407280dd051e1a6c18f8fe71fda109428086c482fb039406e828f02c260e413784f702a21b1407f84fb017a02040c0869b02f906060b084fb010209bcc1c80dd02a202f414784f701fe1b142c5817d9d863e8c0918fec824b0584138828f2ed60d7c7e340e5851e054406e816104e25dacc1c826f017a039402584f70d8a03fc27d808100ea3ad4761829b1d61039608494d90f321e6c3be878501ca2a944dc8a2281bb05441378161307205f406e84fd0096049422e8bb5290e2fd2092c26f04e20584c1c817d09fa012c147976b0486042490887990f361df43c280e5029e288c615832d063a226c56f40e581ca0a4455e8073063a049206ec16109fa05f4c1c827104de0b240258181051e054406e41818616042c07283a103025a8c0398ace83030e7c072837704fe060447e8abd0a1e1e4a0bec19706f207040b084fd02fa045cc1c804b04e20a3cbb584c306ea0424196815114250de627e817d022e065c0b09839009609c4147976b04de04241968ac10b620544507432d82ce0c741e8903482fb065ca438151065a0de429591150f161e5c0b0983909fa05f21bcc161307213f4025826f08ba2942196c32d0756065c1bc873302c260e427e804b04de090c0e083a5267632543cc879d2d3218bcbc387c10c1219e44b385d711360f1e04080751d8d065e0b0983909fa012c138826f078e521c0a8814f032e14ac47e4197832e2d3a1e3c27104de11941e38b3c88cb0584c1c84fd009609c41e443c78b620f1a1e4c3a50212264c1e3c151029d0d7e13780bc82c309c40b0815111e602c413780bd092e3d7a0b0c15106be09c412183c7156605844268d7916390f1e1af827104860f1c0a78161109a35e454643c786be09bc05e83c91156109490887990efa025413883d108ca0f1c1938ff088cb02dc5c596490a0a2e0a1e4c07306be090cb4f435f84de0d7c1378ac704e22d0c121809500e60f245ed85332c322f621e4c86304e209bc5a1809507920b745ec43c9b07209bc1e494e329a60a445e986bf17490f26c1c827104de2d0c1e48b3b0d7e24ba22ec5c90f321df40a8827104de) (q (ReplayFast.packedGroup 6 0x2c6446b8b36811b11ccb8389da810b0234042847e873303740a9425384a2099c5f6421384a625da03ec21300f9052e1cd814a86ff12f44f04371820e5f020c3c797030d0b661cc82d886a7071437b823682d3157c0b443518752123a195c065002d0b065d98402811f023c160413f827e1514209430fa666007a185c30f061500d601a88510fda1e9471783f0863b108c213807080fb01f48864319a1b2438c1f48f1e862731c462497bf18d5095692391d90905092612a8beb04922e6a13fc59304fd0c362108f50839f073c5b342e7906e0ce2169c29f1e5643cc20383bf21ce4b3487d42cfafce20a215fd10d1e8e008488f42bb9dae0fe476942b985760ae4210841f1e410aee86c8f1f004243a215ccf1b077e436a14fcf2b21c21084879428ba0c2108482d4259a3fa46ec17d425780b62f9211ac3712fd908c61128b5e845b50c499f93ff2321084e10983c1080e3cda109cf3f0842441a047c08f0a3d0836b7382c32faa177a0eed4c324fd065e0cb8818839f073c5c4415f865a1ef2086c46304620432095c075025501f67a383e9223101560af807d00a9068ec049524830b199c50e4181838a0ec48b4862c82ff09ac1d681c5070611cc70780fb2f66462c10187b3288d05ce220843f2c2104f61de911e82630d2c975412789123faa087d631101502de1d881c52cc9021e08580b70e660d7c1e5808b0486043c12c807316e60ea40988b690a4604f40b9809102124cec253848f0f361e843258513029e1e14182831d089e049c5a8812501c6021a0b9c52309fa2dbc19386992de645143cc879b0c5e45543b58c0f0e8104f60878259021604c45b483cb16e602dc14f852300e65bcc0668451092e1e643cd814f1b3a182c8aa8785094e024c04884fd16de1fa45a8969301c60842098c3cb0216043c12c8b7307525bcc3cf88a309ee0244a25850316dd043e08583cb1606043c57f964b012204c427b8af882630f2c0858b03016e043c57f83a9155e0df4a1291d51115043e1e5810b16060ea405b808b021e0cac56a813115f2148c074869f030a20ba098cb3f048613f42828091010201d4109410f8796042c58183a9016e2cfc045850315f2043c36686f104ad043e57c84fd0762024499d848f0f32285441089d315aa0e2c4d884d90312059a085c0b701162cfc1d883cb04b609841cd8abf02a604bc0858abb055a0c1418c8aab0506043ca5f838b01222ad495a84e10c9e1b345dd410b87360c944c497d30fba0eec55a40b786be0f2c59f808b0216096c1308abf157a02dc55d80b7064a592c04884fb010201d4795864b0672054c08288bb1811042e1af8b3f0116090c085813104b22dc45b480b70d7e0ce4a078153296e210c35d86ab0b2a15440c584f90b320832098c3b115f22c0405b86bf0672054c4768393296e210c35d86ab0b2a15440c5823b047208341ae822d133a1bf44ca87070289042e25b835f0796090c0858b01016e091c04884fb02a601d404084b711da2bdc2138492821712dc1af83cb04b201cc5b880b703ba024427d808102a623b41ed829f084e119207cd4ff0bf1022e07c81810262022c977810b02e5022e045817f0262016404585070302024407c8139027904c604584fb011604c40bfc507066d04c607c808b0262141c048813902fd03e60458507066e03e4098813921e5060627d808a81f30f2c07c83b5038a090c0c040f9811614040d193230a0e0cdc09c80f91fcd068e05e845c827b1c0c09e8fee82ff1c0c09e90f082e704e419b80910e0604f40b940f982720cdc07c8130827b0cb413082b8826304f4098808a827b032479540f9818e03e404541318a0e04e2085c507011503e62258447088203e40988f811f063e1c443805927121574012803b1eee3da42ac88510fda1e941f880e90fa903e6220844708965b5401c92ef1fc63f947f4933304e2161c334855d1f963e7c0d1803527061072045c24301020afc045807508ba042c07c80c31e3e4f7478d841f07823c849dc8f1c81f303e4213817e81f303e419b833127ae042c0458075057e08d4130813d132e1e0c50c423599062bdc6458a6d06fe10d20bfc08100ea3d1a09ec0f9066e042c15f808105ce0aea07cc3310216020422e808b00ea0e2c2fa813d04c21094797888f1dc605fc07c810705a505fe0838ae8827b0204045845d0662042c1c585f500ea04f4797888f084e3b7c0838c40827b0204045845d021601d448e8425111e041c771410b810211740458075057e090c281833701863c7c211842700e213dc0858f1b051622a41e08f1c82172504c10408b857e0204121808b06be09f40e2815311ee02a4061408b8102090c22e808b27e2042c27e85ae8217020422e808b00ca090c15f8337248e030a045c10b0796020422e82bf04860b3c2f986150c3200a40458337027a030c96c847925e2075c2a284f70d82116c0bf82c3073d022e28184fd0122090c040810b167e117424582cf061a020422e85452afe1cec12185f300522cfc15f83310e5a19fc00b808b046a55c49c9957925c208441b583130c022be457288f514290c4e12d826105ce25d447a8aac859f090c16783370e5a1a02167c10b0796020422e82bf0486030c042830d027a054c05284f70d025fecaa980b9059e16642f185de861b020415f84fd022e024403a97c48217) (ReplayFast.packedGroup 6 0xac005920b07620e3c02796c5038a04bc0c087a90146011c030820b2a3e005a035c38f009e5b14005802b038a140c28380492416033c035824d0329033e7238d3307d23912035c3b1071e013cb62802b038a04bc3d481810c620184023820b2a3e0ae2027c04f072a0544015806b0026033c22f8501026d033e02785030729013e015805d00ce05440c483310541002e0158151071e002c0a2954f129e013c27d84fd07fa04da027d2fb00d62552005c00b09ee0e52005c00b005605441c7812f2d8a18c4030826d044213f40e28339009e0a340c584f70202479c023820b26da16cc27d82b880c30e3c0e283f101ea2412027c339038a0da42d98e54801700ac1c7812f0016004c25980ef01ae018427d804e80c3169c2d484f4809f06540028180809b033c048403b81b6147a015c04d007605441c781c50056013c43e833302d2553c09f833309f601820b4c03b02a2013c199887d0056013496f80c2827f261414f404f805604fc02781c5071e02a4101804707e1013e0e2813f0092140c1ca84fd02a2141c015804d009e0e3c03e91f7083210c448d92df231504fe01d84fd022e141c281802b009a553c09f872d08620c74816413f89fa018608b82a08057013401d8151066200ac27e8117054200ec01585070a0605441858331009a07141ca804900c20ae2024c5070a060e3c116804901522382030c4fd0a0e4aa48fb807c8057018401d826d005617840a8850106160cc4026935b2f75018601d826d0056178427d811702a20cc402682a08057054401d830b06620134015850105a500ae0a8803b06160cc4136804d009e0e3c0e281d1041e00ac000939703ea07cc2428145021a0e549c3804700e2008c33182290f5100ae3629611136a421479390f9214e00ac3288df6809b013c01d8151071e0744097833101025c3caf996c50a0e13ec2808441088e112c026805901225e7c3628145027e07cc7e3806111d21c0a030c20f003e018209fc38f01021404bcf804f0a0e1b140a884fb01225b1402c804d0896111c220803b2be60cc40e281d1041e599409f83b51f8e13e43818060827f0ccc43e838f028a0804340813f02bf0424821413f8d8a0dd4084905280c32d8c102858903061eb43d28d3902d2409414d9112809f00ec02780611b6a1b9c0a8833310fa0e3c6e894370122033c04080790a020e5445b8144819f1c0c08b815f022e1d1c0cb810904ce410a030c151009e0edc067812f00c2140410a80b3002d01860308136819f033c027838f027e1404a61874c82bf042482a413f82a2033c27d804f071e374401d8d85087e0ccc43e813f212e057c04590be827f0544027803b066621f40e28843108a07ec09dc22703d5033e01d8151009e0ccc43e83b7286e018406789830571033e030833310fa166c15c4061871e0854a9c8218809f141c027874f0a860edca5d8737025e13f409f404f876e52ec10a945d0a0e1c9c224403b838a0ec401d83b7009e52ec3a7821500c21b9cbd982410b2e168400b4061809e00ec3a786ef2976210c2f283b1071e071433686c3028a07ec11b80610275013e01d85e5076204bc0e28913071e013c06781450c6201844f981fb2365033e1d8812f038a00ec02785e5286e0e3c06783e104824fd427b8620819f013c01d81510b660ce40e283b1019e27a425485010571033e1c7812f0c41013e01d83b1071e0714097804f129e03d4310404f807650dc0a8833905fe0f740e283b1071e013c44381030481013e1c7812f0e9a211431085a5085900ee01d8151009e16cc19c838f028a02744a7812f019e0bc4465890c85e30e3c01d8145025e05444a7809d009e0ce42d980cf11be0244bbf82f129f9033e0e283b107aa39541b48289019e0d649fa8ff086b30ec417f82a10dfe221c21340cf919636d4150404f89fa521c1c7803b2a9e051404981c507620544048804f06b25cd4121826d019e0a5403980d30eea1ddc3bd91550fc65534b948ca51822307c64640cf87da0a54067435989e60d6411c404f809e1076283808087db1dd43cb982b2e522c0a027c38f0076553c0e2822d009d0a5624b849d00e108b6281850713fd013e01d838f028a005c283804f00ca08b2027c3b1071e07140978631051200141b4403b809e0a54003803b00920fb427e872d0a0e105400b43ed809200ec1f684fd13290fb600382ff25f21bbc1c2c7210a0e10da14ac3b1071e04bc14a838508390a561c7812f07da0a5402743ed809e0ec4281836124a21c9418143858a06013a164c9a5070a350a14ac5030301013e09781c507620e3c1ea82c902a2074414a8009000e03d40518047007601241f6820b009e188c05c824126de1ec400b404f8d8a0ce448d85b326da58444da90a7210a437c79390f90b12013a213c59f048110760c0925106c20be21f8c1c52892462a14ac151067204bc0e283b1071e0f5496f83ed052a0be41b0818109ee16cc19c977f01210fb661785950c2e349a14ad25113d205442d98339052a178426782b8852b140492841b78cba434a0ccc33721810146028907d03320a52028c8e3036e01420ccc19903623bea1edc4f92e56425a1e5d2f12b021a021ddcf512242101c88e43a380ea108c06942f58212012a06dc06523b1036602081010d96494406d80d905f2623417a851f23b64a742f79372873f))))) (q (q (q (ReplayFast.packedGroup 6 0x481c252851f109e17f206fc4fb2375027604e85d3089a1404a2180ab09f60bdc08b80df060a04e406e853330b61d9438d80bd0eb204242c58fb481bf02742e9844d09f6045ca2180ab0caa037c0b88337209e4134222844b20923b740648563005a118482183ef0cea09cc3f7905103a258920b8c0df013a174c22684fb022e510c06e80bd08963acc2358fa881bf13ec08482f6813b13ec17b8109013a037c0b89443017a07ac27d93431f55037e04e868109f60bdc06e86790c5e140405580df089a53f43668883021207cc9038149094e1e74be38c8283e70c94c15839b0f3a13843b6975519b1037e06e80ab0271027634080dd288609cc0b8868109f6037433c850128861ce4055943703e607dc178812f015202f49ec8957013a004ca4984b529fa1d8434381391a766074bd789b51fd90276054809d25aa5b1431880df054105c60b886810156510c06e8739066e09cca7e928305c105c634084fb05ee037412186790c5e1404a21873901560ce419b8273236a1134a7e82eb112605c4ad786cd037e0d8c4c7820b2e1e524c28f420b817a0b5410582f5073613843e18ac885eb2b0c1d287c4811f524c04742f187321a0216fc64317d1077605581dd10ae028a15dc7030b3e1bfc34682f8851715048da41958b0a170491a8052815702ac396850709fa140c14582bb05be447c7a38021032a443216fc2d3032a0b3a169c421083e3d32167cf37077e443a145c0ab0a0e1cb414540ff8212041c63140ab859e02ac27e80ff0c910b3e16785071c9d0aee27e8848823b418c20f90668157141c27e82cf023a0aec42480aa859f141c08e841d00f90a6e0978d20851702040c0411d883a0a2c08e850703010a2e28192a9068a0a6c150411d89fa140c283819481ff141c27e8503023a0654167841d0516141c07f80aa857713f4283983481ff107414585070a060aecba393d70e4e0ae408f812101fe36ac768841f1dad03fe0a880fe857713f417a411d883a141c03e841d05160aec283850327a61074145811d22be054407f923d070257a2167c4fd0a0e60d420e828b0a0e01f415dd2a9054104ce099905e851713f4283934509fa0a6c283811707560a2c03e429b89fa265428385032ff6080211fc45308aa0e9c20880228433084c8044203817a00761018383075a03ec13581c51c1e165c00e973504124fcc283936e803b071413583ad0ffe26849b7801c840702f4bd9894b070609ac0e28203000221642f983ad22de268207bc5e10a02178422289bb235a178411f848502a2224cb2a844b017a03dc1e88dba81ef02f4b908dbb0432384c07b423f937646b4b9085e109f60e0c054973101fe08fc14d83ab07a607ec23e80bd0a3a146c10c844b253a0a8408c819c853702a42f084fb047e03fc08b844b054108fe8d685e109f6012c05480ff235a5c8411f858f136a40ca11fc9bb00e60c14084823f04ca093c3258bee847f01cc05e823f07a23ae210cc0ff0b1e26d47d14183a652000c6dd411d823a060a0c2c219030a438c1df90e4830b102420390e8823b06146d5811d0246101c8254185830608646d5811f1dca0fe47704183830a060c81484072055060e0c28183077e409a146c27b0ffa09e2107c0dd0d0108061008e4f263e0602100ce4f0402083c1e0841f22350806727910d0402447a145ca63022e0a24a4e40ab81560a2c01083bf20b109fe1558a9c84ef1404137c075084a189a134c0dd0cfd08b6a678a8e830309a40c0822d080e3d32134d11f223210247a3422d87f2060210ccf1f1e3a0fe4790421581020b0c2d982d2841f443488383f9221d043608681ce84172c6c57b8b190a8e2c5206ac35b01aa05a2102c3390b660c62100c3e3223100be78c86671e8d009e1dd8027061a4482013c20b005e081410091cd2222083c013854f27a613dc67f9000804f47348588e951c9e3834832912d00a61eb43d2821509ca13dc08e92d727a640bc7ca908b24da009c2ab853902da475c1478394842b393c8328195099e0474817420f83a64442105d11110660ff400391d70a7213dc1fd42059d0a397c2b78700840300bc7998f4903a715bcc1a91dd000e13dc200402f80ea3ccc0e984f70b7a074c27b93d31dea157c2768ee709d644b427284fd09ae35142d68e9525ae3ab48e6802f1e0e153c02987ad0f4a05b4147813f1e9e4a8c13b413f8e1a04fa0e9ccff1d81065620a84130a7209ba0c2c2bb1da9060e20483f91da9060688d83bf1e7d05a619c8829066d051e19c82cf066d04fe341827e826f47341a94133a0ba0f0483140f580de40b41df88dc81df16cc19c82b881573b8c76f841f1dc9022605580b1011211f206bc133230d033e0a3880b102a1e5c3ca842881475f54976403d8be600a447d963d007a511c14181d280d722f42f38a8e80c31d7c0c28981223d013e09c8337141901262d186ed0bd60e9a023cf530cc23d1a020c597257644c4326402b81ae09a40208948801704bc0e2838f02a200ac02796c500160514aa7894f0c62011c1d8828906d2145c16f8e550b66141c0024047832a14e412683ff0a02100a005c151008e0ce4005804f24aa02442d9977e808f0e3c02796c5001600ac0e280470a0e012439683c8808f00ac0a8806b0616062c1d8800b009e49541c796c5038a140c2838049008e0d841c282fc808f) (ReplayFast.packedGroup 6 0x3eca01ec08124e203c47ed8003075a49c404080ab09f60134b878c31007a08ec11e808d0322012a046d2092e8e18340db82f10e3e062c0cb80ff208900f69388003009a0eb401e83872e8e46b41e9946f05b623ea01ec003075a49c404080ab09f60134046985b0c8a4a5c2bb8fc7036600f43ed8fd4811b02348d0404d875a121401c92ef2cca05441ce4003810249c427d80ab00061214b6a92ef00b603c402680b706be3f82026c3370272082c0484003a4e2000c0268059271223ea026d271000602ac0268337076200f2026c0030476020493884fb015613e4bf78577271202dc30e864502720132001c0ab00ba000c06b83390b6605940a0834f1b521854311835f1fa9050602e814082cb0d2c0a0d6c502a5035e999808583ca054a001d3330012000a021c08522a500ae11d83b104720d740e591810a51003606b843901ae00ac0218141001a11fc911851b02de16a4055844102e6059419b8339265a18020b7c0d7005612140218141001a184406f844102e605940dd41418b3610ec23f848508a6173c9b6404381ae10fc06b843901ae00ac0068485300a110400a402b9392010c0b7817b04e6035c0df8029015605040068277087213ec8dd8df92c22020c19b833907620a0c42b81df2b6e165433c80ab005210e427d83b10506215c0ef95b70b2a46ec2a485a5081e14a401597df2dfe09020efd1bb0d825f543fb91bd00b60c0a0bdc0d702de0504021800d09f646ec0bd41bf81ae0034021814102de110413d84fb237618020ddc27b02f7021c83b416f9392035c0a0800d09f646ecb08816587a218020a0c43f01ad03961d38b8f0bb50386c12814102860b9a021c0d7087e2724021800d01ae02ac13b84fb2376038489880e5005250dcad885a1074e194c2bf94ff0d89039604196111bf202ac30083d103d207dc52b827881c307ec30040838a5e0b22006c00d008710e406b400d81ae07d40dd81ef0a72102c207804325e211fc22a8e630b5216942d080e50002059420280ab08820384a37976b054a0abc04d800d2e8e09a4b69400d815614042f98e490a720c1419b800d02de215c33f824304e6012c52b8529037e04140bd814f2ace077c0fe979501062e820fecb9100e6184a0efcb7316d22dbc4b78b7082f705ec0f0970903be02541be8a7482f71ed43dd882b2272137c28584a7222a2a4c53794a9152905be6b1831681c34bc423f84550a2a17cc724814701c20ce419b816f124e0b94837802281c31b7405d8dba8087398c242847d2aa6010c389845502f605e401182a512060384172811683df035c07281f5037600041d38577090a11f40fe851d0156110427d91bd262209c48dd836103de276c52b43618aee121402d84fb01565dacc128151066e2f943fb802904f658f2138c0d703ea03941d38577090a13ec98891bd08824edc138982502a209ccb1e4271828e367a0fac59b087615c41d380e588a6039489841bb81ae110427d91bb069106c60d88484828f07d4b2640d7828e09c406b91cd2cee0d220d8c0430111035e06b83d10375035e138814703624734b3b80d70156383472782ff047f04e415c40d781560bd41388001066e0ce411f84f101ae054c0f288ca847f09c40a383372cee13dc8e68e0d047e02f46cf893904e509c60a391cd0102005201dc06909e200ec42e423f876205a20ddc081028e4734b1e41478b3606ec2b88146837702ac2ef4147836247740038013306a4f148e681bb277a11f424280ab047e17842b680dd09ee38341388147042906ee20b91cd02b906c60d881bb087a473400a41bb84ee4f4a0d8c0ab259906b60d6983320fa06c40d98f12835b06b4778907d037641fa0d6c1ad1e4206bc78641ad835a5cb21acd4d9240e1e742889466808f011c1a2c0ff0689011e02381b6807f13b408b403180623abc2b08151007e080c030403f807e080e9238203304900feb7f847b0dc100c60188151007224a41d6839d125900c62fe8031007e221a018d0cb1f2617f402c826504be44349c4803102a2422469c85690f4e1fcc1f788f3070621da1a9c31523f10d1638181971dd10cce2af8bdc866315cc21541b7a19606dc866431da28e32a218cd1471a250c365d18095154d0c2e29e96ee842716642ed839724121fda019c21300661b6c36b81970c6e2eda17ec27d22d20d7a17ac2770a110bc61ab89d485c309445f74207802247fa0eac9bd047a532c1a796e8821b081c0ea810c83a355c428092d8813b13ec05585b32e1e30c404891830415023ea7594f90dfd00a60558029011e0ce404e419182123ea204ec08f013a510c0e886730c8219c417083db131646ec90b8191002e15d422642e1a886074405e809d0ce6023c05580290b6614041459437167e3f52145c5b303e71b144da90fe83a300a4a2181d105c209ca0e8c8bd011e02ac01485b3011643020ccc4891fcd023e014809d015607440cc82e1011e4bc4a4c80f304210666a2186150c3a11341398b3f02720662047c1d1071604bc27d8029013a1404a2180ab05c209cc047828b01663092047c73929f24a24a7581f30e0a0ecc45e8283128e023a170c4fb05ee510c05e8029013a02ac30b844d022e04e419b820b82123eaa0f9d4fd0ec20cdcc0e41d18052054a0b8c109106100a6a2180bd30b61b3404e85f301ba00a439c84fb05ee)) (q (ReplayFast.packedGroup 6 0x852019c02700d60034001807c804f01cc05585e1004e00bc19c85d5007a014419b80031e32354417e40278156009c2ea8001000605440ce824d26da00cc1018560804f02ac2f084fb0006009c94b8599042621b437f826b24120f44118402787a202ac2f084fb04ee009c2ea80c1000601541d5805d05fe0c24440803301b20a8202ec027015609dc57d974730b601749b680f7062d017601380ab0bc213ec0a8985b006603dc0be4055815609dc0138afb0bc213ec001974730b601cc0a8802a804f0f440a880ab0bc213ec039886d30b6000400180270057045c13b80ab00965f14188832718c231cc533835118e1009ea4f88810339000605580030ae201542ea85e10bb613ec000885b028e00f401981792b220c5cba3899528de0a82000c0ab00aa07640138003005600040308265034900ae2b880ab00aa178491481d90baa009c97880a71c9202ac001805d015200ac13e40a98dba02f46dd40a78ae202ac02a85db0b32178427d8027000605dc0bc805d06be0994c2d886d00e627ec1a2405584ee000c006806b27a601f2013c2770be6009c42d803300d6602a019c0ab0fc9009e2f985710156000c05385d50bc2176c0ec922900c2121427d8599004e5cc4ac0865900aa616c43686dd0066595a053c57101564ecc035c445016d01862b880ab000617542f085db03b248a424284fb0b320154b98958130b621b436e8197017a01cc76240278ae2195432d866703b248a47a181a1215900062b880010156000c7248027088a02dc24281d924521c8c42d97312b0244b40f6806100ba099427d80ab032e131c02a405d80e60172030d2090d1101760018f1525e2000c7574055807a0144015827d090a00340018017007a01440178339066e05742b895811cc6240c172963480a314746c7847c805700f4001802f06720cdc1d88055050644fc006801700561214ac0815c805700bc19b8003007a003400b856b26de4db4391802a807b00bc19b83390506000c13c827b076200f4a87933100a2146c23f81fb08f9014613c83b105064cc42ea8082809f002c0a9403d87620894111818b0312270c0e38611074e220c1fa80a7018211f4011851b116500e600b88cd035900be039803900060034280804f0b66235402884fb00ba00f42d1802f25e64af49148060805f013c2d98003001a140401c805109f6017401e85a311aa00bca7e9371239e0182017c04f0b66000c00685010072014427d805d007a168c46a8e1d0c8e1bd49b781d9005e181202ec28304f209ec1128229043e0e2417d82f90b3e040c505829b2fa1014646a85b300a209e413d805d02ae0f3202ecd3f1a7a45a2028c05100ba22640de8f1103b20f7a02ec4890cc23c3a028cf17035606e40cf8ef71e960764784404f80063caa01ed09727ce014201cc1390006577200fc321064e110a001cdb5003e000cb878081007209dc22384b5007a485c02780dd050213749fd88fa809f00f490b93230052054c09794cf0ca614e4027828127f62cfc4b8404f84e619cc0548484807b09a4ad8846e8073613c05b401fa4e236d4001800d015609dcb879323186212d400f8039034600f41bb8fa901ca03fc979822d017d00f60d18265036e4bcc05f94cf151e1c240274039803e000c6da808124e2111c055803d00724bcc05f81c900ba1c242be9131151d01760a9804f00d6555a01ec0031b6a49c405582770102007c01e91ad00965c3c25a9323001a5444398805d02a609f411980a92a9e25c47ea88931cc5017602e953530b602fa02ed20901ca0a4c1278bdf13ca2fba01ed1ad264601740c9818f24564e2497a97d510723f1caa78039007a1a740d79002807309940db401f800636d40409271088e5c3c618932304ee003413c827507a205440a391ad2cb23f1c0258039003e57fc0b2811f18c900e613a814700720c3a072cfdd1fb212247eb40d781560bd205bc0ab0b9a174c0724003810213ec8c180032e1e30c405b8081015609dc22584470182050406e80d700ba089410d938925de4bd49048fc71c3a27bc23f851b090a48241d6800d02de012cba3861f262a1274096416f82ca047e0b781b31f42047c7d9416f9fde3f8c7d5884b1fc905960b281b31ede3e0c26d8f8a82cb3e5c7b884db1f21035e0a0800304d6020422580b701ae351c00f41418006020422580ab2e1e30c405b800d02ca00e4977933302820244a21816f0cf208a415d82ff027205ec0c8cfab09b63fba0bdc109209505bea2185490ce616ac3fd94750e0505960018081088e09dc05580b7090a054c0b2827b013a1524339861903ca0e2c99987fb058d059600195370102112c05b81f916d65b120a0c30104f504b60cb80ff1f6d02de00183d1016d035e0a896c881831474060847c816f02ac19b80032506035c0c580b681af02ac19c833705060ec404084fb088e035c13d94430a921bfc4be848481af44fc3089690816f000c04084470a72035c05b814727f5035e0558085810a0ce205bc0ab066e14e419c82830762020427d809104ee0c140378887265e14a42cf8153051a23b41c586c105ce038c046c5790259013600093972b724e4a001c52d0086000a01ec6950d3a4062001c081000603c493884fb007a023402681af1f8e5fbc0a881b0811b0eb40e284730706599497789ae809b5c3c61888090212) (q (ReplayFast.packedGroup 6 0x984c2140838156009c0338083010a2c0c59b88c715a102164948083092e27da041c083125202ac0138067003e125c4c882611bd1020e49480ab004e019c3df801f092e37a4646407f84e63f82014c0bd078d009e033950f017a1ce401480ab01ae48540138e0d27a21d7499b820700ce00a405e80ab01ae48540138e0d0eba04e419b808100fe0ae433a829c80ff00a405e80670156035c90a80271c1a1d7499b80070ec20d5c1a586410e72543c9e88277034e4f4c09492e52715009e09c833700520204013804104961904965406780ce037405e84fb01021582033c151017a035c06e85610bfa112cb64828128a1018e08b8061821200da02ec3370272045c03997c480b30f2c0a282c53106564202ac14504220ce42694053820e312a015c10901ce1494685833b0056618438789e680a32cdc1908ca8809f5cc44819580809b0afc16982ce808f16cc020c04121c606648764041824e3f9201ec35318d60c946234039810200b601b802d0b5a060401c80411e8e107c79b85ad030202ac01e850927a6135c2758f57239a475c00a8f0b254604fc7aa4041806e00841df910d1c1a449c0208d15224901061df8021221a00f49e99089036a02ac28484d7239a04fc857403d89ee104a01cc02d0b5a060401b8539007200841df910d24da03d201cc5ad030216942d485a10a8a00147a38d4f1ea63c2c7ab841f0cba3cdc01c8f550ab61c340ca805123c2005201cc5390a8a02ac26694c30d8214241fd91b508ea4f42016c02d084a3d1a016c425223e00b4954902c805b01f47069127306a13dc8e690af23ba4434016803700ee04848168053053e0e543d693c9051e1e943e39088806f418c01b905d007200f4020905f080e613c7754041807a00e401b81d320b900f601c803720ba419c1df83f91dd64d3482f4039806e00e482e4037807a00dc1f384210266105c775403d808e3bac01b843f20be1224834803d07ce3ee402080c9208d010633a822b0081011e2258036807b011c01b844b0102011a01bc11d006e011c2208037008e417c14a8655007a12247b990691f72031c823822b264500de08e906707ce01347b9848508fe031406384551dd6411c7dc95370882016405d903920be088c01b9040809b127401e404980b20caa01ec11d20ce0f9c026845909f601247758017005a3ee44db90690b061a948dd803c809b011c024d6d51f71011e77580c51ee603248238fb930ea40e42b49287202600b421080ab09f6140414a8073024600a406e849701220fbc3fa876702da03a414c8cd919b61ebc641403d8352410201cc4471dd610e482f906301923ee482384892a4e41a2017cb9f04b63292015cd771819008e2f38330801b1a1494b400380020c2c0068023005600bc29883f727264e5c0018001050e0e2439d8545007a388c01c872900c604e414e403d866e4f5498d82e300671464347402f81be005a015c02300020c2c4984023801a0004185827904f6088410d8023009e0e24abc8e4916ba495c6f98189066d008e29e814727224c0c0f8939709021474abc400d801a09ec000873b061609e401181f10a7a4e440e2802b07ee4e5ca9882870902147452b89bf05ae04e409d4023838a37e4011961080570714000873b002e051c06081730047054c1c78a56801b0004185963c800702f41808dba8003000c0068001002e0004001802f006600ac011854d01064e4c9cb81e706521dca011c02f00560eac019805107ea13ec00080ab0006008c70e988d05de0bac904862900920f3c2f693911be60da2011c02f00560eac019805107ea000c000800d12f200f4111821b0316062411286f508a617c4a79847b103a008c14483cf09dd00f6017985b005600cc06e805100060004006897904ea02fc4e186f5031a4b7405e80dd04ea0eac00080030ace0a2416b83d10a7d00ae017803300a213ec0558003252e616c01e91ad00e605441e8802a807b00bc01e803301ba09d49c980ab00a213ec94b985b000209dc001807302a20f441e78df300561cdca4f974723b611d41429776807b00bc055805109f64a5cc2d803301ba000c000800d007a09ac9c993052c2100f613a80bf138616ac37a4033805e01440008003006603c405e82a3041d00ce00180012c860144017800d12f200cc01e8277253e0544c0c8e2b25ae060a01ec003000224c40178151000602ac13b800100a213ec0199643007a0fd49c99397235a1b041f2929730b601341528047075a05ac89f4047815602fc0398046809b02ac27d929730b646b40018073005500f608b806702320eac174811524aa06b40269393272e1e8c1c195ac8067000c000963c805f00bc0a980332a9e4e4a019c003015600040198051007a24c2017c0ab00a200cc017803d07ea398c0018001126100ce02883f5000202ac0018055006658440418df902a60cdc19c838b05aa02f42ca89bf043a19fa019c00100ba19fc02e8055000200ca02ec05107ea00042ca86ed00921a04180827280ab01441fa939300aa0174180804880bb0004ad840558002000c0a9954f1cc60d22019c0ab000619e401983370a7d01460008003001a0602019c0dd0c3a13fc2a4402782720cdc0c2400184ee02ac0018001004e01ac02880dd00665fec96597b30b3a01fa028c02700d609dc0ee8001015600ccbfd92a9010a) (ReplayFast.packedGroup 6 0x8fa003c0090022001a004c0ab00260cdc19c82830716007c004826d000e001427d91bd237e14a401d8a628027001c055801309f6005200cd1d90a3d005600f83b123760054c3d81130ff6096200ad1bb003e0ec4a21880124b216941bc4013800e02ac002801f288604e49ae84fb1b0a00fc048805d065a43c482a8497133d00260038009002301a4206800e8013001c00f84fb03b5001e0558005025e007c27d8011000e004c00a801906720e2cb628009248e011402080f880130e2c4b0809b095e002436981ff00521cf2022c0ab00320ce41c5801500b2007c27d8011025e004c14192b5000e5b144b08005248e01043648457015e0b9c02280170ba61a1c1b2404192c2510ca6586d30e7a0584014c5d3002d006600f801512c202ac27d80130022001c0028019005201240058041061261ec02381148083007c0088013005201240058091000a01040304049825e0e2c9dd925502ce0d349f04019803e00544b080ab09f6004ca2187f725fe0de439e801907161ca4ac940198156007ca2184fb002a258497f94b706f21bfc3fb80130022001c002812f001616cc0bb808f0cfa1a0400c9259045e0f540a184450219011eb87981b1b75006600f987b022a49548e581312f71005605584fb0022001c00a8019067216cc7f8402993ae200200cc01f04da004c008800528860e2cb6280190052010608a803ba4aa5ee2014c283071604bc00f8801044a015c8ed4019871604bc3fb80190d92026c47f80af26960bca00cc00900321ada00ac0ab09f6004c0088007000a04bc00f94432f6648048c1821d044661ec923880100aa1fdc00a8339054e4b8415884af056e0b0406a8016802b58ec13b810080270244002801f28860cdc09c81170e0605ec13b8191230601741968bff092e43c2008c12f003e0d2c1ab835b0762295c09c8029044e08a40204007800e13ec007c0610121001e00f800704da13ec00296f9002630c4c3d8082800f007c05584fb005206240028011002a18fc22b8961288609dc003800f1001001e002800703fe007c05584fb005206240098011025e61ec618805b0262174c2fc96f91b7500a604883370272045c045815e802b007c4b08007002213ec0558005288619f4a138029297200ec19b81392b0a005406181c50e0d00ee0c4823906ba07340078302805361ec4ca8bfb24aa0752007c12f0fee0c8a002c0291b6a00a427d801f001e02ac014812f000a019c01c803b09d201f471592cb0c8619f2014c00f0052011c02491831fc1012600786811d5e158404f81d1009202e2023c01f0596021a014c01f0596021c00780d7088a10fc9388f191fc200a4c3d8671090a4b7c80d4029a196434c24490c4804f007c18292590271005619b81390081003e01380a504ee02ac00f80292dd604bc0a1800f044a4ccc110821b002a19dc955847d0a36295c1b482ed007210fc03580412af216ca00ac12f0cf22f54949824d002e075c20d400f804e050c0558029003e04bca21800f0102111c99e84fb002a19cc10f822908fa146c52b82bb05fe04e47f84015a6ba49c401380a500f24b7c13b80ab005223b400f82cb025e19e45ea86152a625ae4023400f803e0b2c0558027014a003c27d804d0052017c00a8675087e0194763819b10de42aa032cfc12111017e00f82cb11da02ac01380a5001e13ec026809102864b7c13b8029048601b4362808500be19d43fd893f060a0192042c12f2fc611dc343405f803e510c27d827700da5f5497f86c5002e017c93d82bd04ae46f2036c2e705860a2a02fc017012214e48de805b00c10136048801f288605d40929391273e4e4c5ea853d0fee005c089935f045200045f28169065a04e4880400f804e02940558029003e0b2c007939f27260132007c0d725be029413b801f2dd623b4165805f086624dc19b8215001e1b1202fc27700be085495180a30099017e06b801f066e0ce4465806d17c9009e055801f00525bac47682cb004e0e2c04d821101c6017c1828337031202145f2808d09f613ac408408d8122020c037808c810b0cdc088936101073d847ff80c51d8d017e13b801f2886017c09c83b10312368c8f482830222070202fc1eb0102111c02f84850ce60102013c0ab067216cc01381ea80f7007c18294750271019600f94431bd2091a023c0e10586011a014c0ab00ca007ca9397b3059609dc0148679273e5fec0ee8255090a038422d821480530194a93867909f661ec048802904ee02aca93801f043a0194111822723065ecc47682cb025e11149cf85cd00d6174c242873d0286295cabc85b302f607cc14b848900f5019600f8223044e549c33b918300ca13ec033c2010059019613b80ab2306480406b987b0052005cab8847504ee04bc02b851f292605a417f81392f7500a606d80650872491c23f4027813a020200fc06702a6020c47680290156009c00f8085014e2f0c65488411956093c530814d00e61e643ce879b22aa1dec3c280cb012602a41f98c972d4e5a4c5a38b728153009c03380a7108202ac0a9808311da007c0428bc3049e02f430e807e814f019c01380ab02a6020c476801f010a37a449e87bf15a1007e00f8841064a119c59a83eb159902160338153010623b401480ab004e0214221964b09f60242042c39b055a14d419f80850c76094408d4085959e)))) (q (q (ReplayFast.packedGroup 6 0x5efc18c401b8002000c05583b90036024413397bf1bd2485402e401b80020e6c055800304ce60ac033879706421f741e183731669001e05580010006099c0138007059a317a003c0010156000c133806b000e0144000839b0006006c13380ab00d6001c5528021029e0e446e888ea800f00041cd80030036009c0558267000e22c46f4400780020e6c01080270156000c1338007059a2d82003c0030942009c000802f0066001cae3885e8067000c01380ab0066235c639403380060f5c000402f800202ac00184a1004e099c1dc887d00160f14033802f0fc60244432803317e631cc1838c3c806752dc27b88430956530c2f991b90931001e05580010006099ca5b86bd236a17cc307866b0c5e1bcc0b88006804f00041cd80350006006c01980ab0772054c01380570fba098c59a4057ab8e000201ac0010156000c01a97bf19d500d601980ab00060e34490914719d900ce05580010006099c0198c2306da453a019c001073600cc05580031ba6006c01a8c3b154a002c02c8bf0806b00041cd80031ba600cc0558537006a014646b8aa6806b00cc29b80ab0002002c0178c3d00b22fca019c0ab00020ee401985f7039d00ce000839b0156000c6e9801b0042053c5d0802f124a2e8a017c8d70005008600184a10002099c1b798410bfe02643ef87e30f6e20343bd886503c2078c23680d302b623640aa83470386157401081b50b0657e442880350fda1e9407592bf00ae1a5c1a04027800600041dc802f01221cdc1338033078a1f8c3bd8027218252dc15b8591012613ec1d140338726248400083210156016a017c39312421cdc05580010006099c1dc810900ce0c840a58051157658540348acc804f009c0348032800b001401740ad800a0bf201ec005007902a6002977c814f001412e40a5800a0722051c00507b102860028252813f0014636409d800a48e204dc0051949023e0028d10811b00144e6408b800a3242043c005152102160028cee810700145c94047800a011a040c005066901f60028b6c80f700145ce4079800a2e7a03bc00514e501c60028a4a80a70014550404f800a2a8a01dc005017d00c60028ca2800702ac000955b0f2e1f74aa6803a800300140018053015600c454f80011a1e5bccbd280770f322fac686877d005a2e6c14882b304890006002800300a602ac0188a9f0a663434000804f1736552c3c58797242653642c08c6a8003001402980710156482400193eb000200ea038c0050006014c0558031153e01c406785f3293e343443a80050006014c0558d0f00e200c454f8d0d02c619ecb938b9a80a7054c018c005000605440558ca0800702ac0014019a28e014a007c117001d000e002803102a201ec39c800319121284403845117820ed46ae8ca70e66006429385fb001601a418980792426024c3cc84af101a45543eb8c9308d212e4b28400380f601f48d68739006205440018005093a25345e080690626022cb724003806205440018afe80fb01ec018815116de1fac5e083b51aba329cb04926280f700c40a8831c8063054c055803100f6451c5538081005a01f2040c005015602f405f821880fb02ac689838304d6464c3cc94d90292017c025407b806202ac8a3849d17460c3412f8c33020a042401c8d088063482403d807d093a3ffcbd9822b24c200c45458eae80fb001403d80ab017a09240ac407b842e013ec2d826b13c2013c4ed87db0ac1013e00289e103920e0cc2d8739240203ec46f925b0d1a5a5401c804e80d304bc0344077800a5bccbd2879917d61df4b93954b1735000e002806f000601da03cc0051942043c1b340198032001454497bf173501b6002826705c101aeae4877d0fbe08d2034d1690015019eaf1982a80cb1094217405f820a00e200bc315002d00e627d803880bb0c94458405b873e00ea01ac569006901661b682d880af06d4199400d8156003202ac3b90215013e0559296809b00145994049800a2c9a023c2ab152d01160028b308083001450f403f800a2bf201dc005165d00ce002827a805b46b41544029800a1782013c00504f1007e0028826803b0e844d6401990262dba00bc2d10676504a00ad87b1ffd004e12f831a8023001414a4009800a01c2003c117006d001600f9443000a03741d68009000e0e0c14088a7038a27843ab985f0a760074050823714b2082407884fb065e0ad4152804f0e0600ca003c00501ba00440a896c9000d004600280dd02a20044c1292470ac10026004801f000a0eb40a880dd016202b40e289e106fe05fca3d9247046d004600280dd1d5d002600280dd1d5e001406e8007a30617f2002c153003e04bc002800701020044004826d038a002ca7f89850156035c00a813709da004c1aa835b00f6104452b85df0571005600f8005000e0204008800904da07144c2807c802704dc272885d06b60062008c38b0726001c2128081015609dc19c85b30d8a3c7c877807713690026002800701020024b7c8145279e01f406b808109da00b2004c0070102001400f80ab04ee035c2fa8009248e00448e6933723ba383427687fb2322009c19b82b88023001c00282770bea02ac2128081025e081400b958125be02cc05182e704190026003800504ee17d4040814500fa001c06b80ab0102001400f91d723ba13b416f80ef296e22ec07980ed2532) (ReplayFast.packedGroup 5 0x2e42008c5f30005003e0028097019e003c32d95cf2bb21ddc19d9558801f001443997550676257440d400b9aae001600b80010016001400c807124221e6c3c28011001e01d41b8921501190066000849d003e005e27d800e8017003c005800100220ed4002801700ee17dcaad8325029e1e5c40787dd1312014a00bc0010022003c0028533242a616c029808d0d9a041c00b84f7010d004600780050022007403b801909f6109200ec001000a004402796f30f2e1f74192897b0081006600080050022029c02794f1011a0ec48a2862f075201042db814f08e22992008c00f00be00148a3849d02921e743bd88ad1449003e00782f704fe451c023400f800253643cd91af0212592c002803730f6054c7ff8425093a140402780871186616a002c00502a2003c15580190022009c00094d90f3646bc3cc8109093a00842a3808b094e121c6ce4019800a004401385010849004600780630555003e00292150156002c0a8803d011a484c083879b0f0a13ec095400b89f6004a002c1510002001424e8011001e0064a78800b01190066000809b00a20c946f483b700d9003e002849d001e026c2fb8078801f000400284252c96003a002c00102a200148a396f329e21e5c04687dd0016006402a93cc803305440059147075201f42db803e8017451c8a2800b014601a401f8db100e65ecc4438d5080170004b7987970fba451c19293cd131222d4040800b04c2451c022400b825e00ba002c001000a0c946f4826100ae0132002c03302a2026c0058005108617cc00c803500ea13ec7ff82ab30f6018200cc0010eea1dfc3cb886929b20194007c4fb0555002e0a880330002026c1c98737108652dc02c91ad0c1e01a40058c8d0032003c62583af0d7e114401b86b30f3215ec64b96951fea148400e8daf097500ce0a8803300a222b402b8b0280b302f401d92491785015e2df800080a30004047809b2ab60c940c3403582a2034413388ad160500ce3ba879729b2052402f82aa806313ec1ac804a804f4854a7e88bd05561b343178358800f001c00040218002135cb2580210136009c01840218002592c09783252b4227b40338021067a0dac040945b013e00bc04780a100f607149b2402f8e6e02b200fc3bd003d009e1c98921001d00864388000803f02ac014911e800b0014133825f16e5006e135896b038a0eb41c189e102fe02a44b989df11e225b400f4013800202ac0148007884604f2001c25f06f6025400983432b9d000600083b902a6006c1c980070002000c13383b9004246b46ae8dd11c4e01fa010c01b000e000c8d69147015600042fb8ba2803702ac00080030036)) (q (ReplayFast.packedGroup 3 0x5eccc3d80fd0541001e1378003000a0334004850109f6561c042804b0f0646b41bd8082800702ac0018029000d000e0098005228e002c299949f0be6000c00791ad002d003e0098533228e003c008802d017a1b5401d90088027001409a8153093a0054c2d92090d9a18bc0188012802b00148a3800f026a0074aa48015171a006c05e8bdb0076492200ac49d000a00640a480370f321e743be91550ef61db416e951d003e034403a84fb0029007e2f98093093a196c248844f090100768a3849d003205243ce877b115a2ce200cc105021200e40254011801e0014299949f00222e3200bc001000a13ec2808b990056) (q (ReplayFast.packedGroup 2 0x54c0218ff51ffe36c46d690052d1e3fe42c387112016122498586a5201a40247b08025001a02740118089014a131a005c00b00e609bc0018005026a13ec2808153001e0044c3d803702120122008c9a70ac1003e00281350242048c01b987b132a02d47d2400b84de001409a84fb0a02001c1828ec72402) (ReplayFast.packedGroup 1 0x10156000c002813504de002c03780cd000e0024193831f09f602042258441088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33878 : (runProg 6 (evenMask 217) (s33878,get4 s33878 0) p33878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h108 h112 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R Z7158 u7 7),(R u1 Z3 1)⟩,⟨Z1140,Z4724,Z1140,Z1140⟩,⟨Z1762,Z5595,Z1762,Z1762⟩,⟨Z2754,(R (R Z6400 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3861,Z7517,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1261 29),Z5155,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5716,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z6626 u64 64) u104 104) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4307 u84 84),(R (R Z7732 u64 64) u128 128),(R Z509 u76 76)⟩,⟨Z1411,(R Z5371 u84 84),Z1411,Z1411⟩,⟨(R u112 (R u108 Z2279 108) 112),Z5857,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3047,Z6809,Z3047,Z3047⟩⟩,⟨⟨Z941,Z4526,Z941,Z941⟩,⟨(R u93 Z1527 93),Z5472,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,(R Z6106 u7 7),Z2575,Z2575⟩,⟨Z3432,Z6982,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7248,(R u65 Z32 65)⟩,⟨Z1179,(R Z5085 u84 84),Z1179,Z1179⟩,⟨Z1821,Z5621,Z1821,Z1821⟩,⟨Z2778,(R (R Z6448 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z283,Z3884,(R Z7580 u104 104),Z283⟩,⟨Z1330,Z5188,Z1330,Z1330⟩,⟨(R u8 Z2046 8),Z5747,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2967,(R (R Z6706 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u12 Z573 12),Z4362,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u12 Z573 12)⟩,⟨(R u12 Z1430 12),(R Z5400 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2334 45),Z5964,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u108 Z3086 108),Z6833,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z995,Z4563,Z995,Z995⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5506,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2613 113),(R Z6148 u7 7),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R Z7047 u7 7),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7331 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨(R u108 Z1853 108),Z5654,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2818,(R (R Z6490 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4155,(R (R Z7642 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,(R Z5328 u84 84),Z1356,Z1356⟩,⟨(R Z2158 u44 44),Z5775,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2993,(R Z6743 u7 7),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z708 80),Z4430,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),Z5421,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),Z6006,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),(R Z6857 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4608,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5539,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2650,Z6192,Z2650,Z2650⟩,⟨Z3540,(R Z7086 u7 7),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R Z7371 u104 104),(R u65 Z125 65)⟩,⟨(R u8 Z1218 8),Z5129,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1936,Z5690,Z1936,Z1936⟩,⟨Z2850,Z6556,Z2850,Z2850⟩⟩,⟨⟨Z455,(R Z4258 u84 84),(R (R Z7696 u64 64) u128 128),Z455⟩,⟨Z1390,(R Z5349 u84 84),Z1390,Z1390⟩,⟨(R (R Z2212 u44 44) u47 47),Z5805,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3023,Z6770,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z5451,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z6054,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R (R Z6900 u7 7) u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z1118,Z4678,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5569,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2679 u84 84),Z6276,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3616,(R (R (R Z7117 u7 7) u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R (R (R Z7169 u7 7) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1145,Z4731,Z1145,Z1145⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨Z2763,Z6408,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5162,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z5722,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4318,(R Z7742 u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1415,(R Z5376 u84 84),Z1415,Z1415⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5861,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3051,Z6814,Z3051,Z3051⟩⟩,⟨⟨Z979,Z4538,Z979,Z979⟩,⟨(R u93 Z1531 93),Z5478,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),(R Z6120 u7 7),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3439,Z6987,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z7259,(R u1 Z37 1)⟩,⟨Z1183,Z5089,Z1183,Z1183⟩,⟨Z1828,Z5635,Z1828,Z1828⟩,⟨Z2782,Z6456,Z2782,Z2782⟩⟩,⟨⟨Z293,Z4130,(R (R Z7587 u64 64) u128 128),Z293⟩,⟨Z1337,(R Z5313 u84 84),Z1337,Z1337⟩,⟨Z2107,Z5751,Z2107,Z2107⟩,⟨Z2976,Z6719,Z2976,Z2976⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4378,(R (R Z7836 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1440,(R Z5405 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z5978,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3093,Z6837,Z3093,Z3093⟩⟩,⟨⟨Z999,Z4579,Z999,Z999⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5517,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2617 113),(R Z6160 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R Z7056 u7 7),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7343,(R u65 Z70 65)⟩,⟨(R u8 Z1204 8),Z5109,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1860,Z5660,Z1860,Z1860⟩,⟨Z2831,Z6510,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z372 8),Z4164,(R Z7665 u104 104),(R u8 Z372 8)⟩,⟨Z1360,(R Z5333 u84 84),Z1360,Z1360⟩,⟨(R u108 Z2165 108),Z5783,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6750,Z2997,Z2997⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4442,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5427,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1077 93),Z4616,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u80 Z1638 80),Z5545,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2654,Z6224,Z2654,Z2654⟩,⟨Z3564,(R Z7095 u7 7),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R Z7394 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1223,Z5136,Z1223,Z1223⟩,⟨Z1945,Z5697,Z1945,Z1945⟩,⟨Z2859,(R (R Z6568 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z475 12),(R Z4274 u84 84),(R Z7706 u104 104),(R u12 Z475 12)⟩,⟨Z1394,(R Z5354 u84 84),Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z5813,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3030,Z6777,Z3030,Z3030⟩⟩,⟨⟨Z905,Z4490,Z905,Z905⟩,⟨(R u93 Z1499 93),Z5457,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z6062,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,Z6906,Z3331,Z3331⟩⟩,⟨⟨Z1124,Z4686,Z1124,Z1124⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u113 Z2713 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,(R Z7122 u7 7),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7180 u104 104),(R u65 Z24 65)⟩,⟨Z1155,(R Z5075 u84 84),Z1155,Z1155⟩,⟨Z1811,Z5607,Z1811,Z1811⟩,⟨Z2770,(R Z6420 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z244,Z3876,(R (R Z7565 u64 64) u128 128),Z244⟩,⟨Z1315,Z5174,Z1315,Z1315⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5734,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨Z558,Z4331,(R (R Z7762 u64 64) u128 128),Z558⟩,⟨(R u12 Z1421 12),(R Z5381 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2306 45),Z5871,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,(R Z6821 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R Z984 u84 84),Z4546,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1535 93),Z5493,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),(R Z6128 u7 7),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,Z7003,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R (R Z7282 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨Z1837,Z5641,Z1837,Z1837⟩,⟨Z2791,(R Z6464 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z297 u72 72),Z4135,Z7618,(R Z297 u72 72)⟩,⟨Z1345,(R Z5317 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5757,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z6731 u7 7),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4399,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5413 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u49 Z2499 49),Z5986,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,Z6842,Z3105,Z3105⟩⟩,⟨⟨Z1003,Z4587,Z1003,Z1003⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2639,(R (R (R Z6168 u7 7) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3505,(R (R Z7060 u7 7) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7349,(R u1 Z92 1)⟩,⟨(R u8 Z1209 8),Z5114,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5666,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2838 u103 103),Z6524,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z4178,Z7683,(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1370,(R Z5339 u84 84),Z1370,Z1370⟩,⟨(R u108 Z2178 108),Z5787,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,Z6754,Z3002,Z3002⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4447,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3209 u110 110),(R (R Z6877 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1095,Z4652,Z1095,Z1095⟩,⟨(R u80 Z1649 80),Z5550,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2665,Z6242,Z2665,Z2665⟩,⟨Z3575,(R Z7103 u7 7),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3847,Z7496,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1242,Z5142,Z1242,Z1242⟩,⟨Z1949,Z5705,Z1949,Z1949⟩,⟨Z2867,(R (R Z6598 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z495,(R Z4286 u84 84),(R Z7710 u104 104),Z495⟩,⟨Z1402,(R Z5360 u84 84),Z1402,Z1402⟩,⟨Z2230,Z5840,Z2230,Z2230⟩,⟨Z3035,Z6795,Z3035,Z3035⟩⟩,⟨⟨Z927,Z4503,Z927,Z927⟩,⟨(R u29 Z1503 29),Z5462,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),Z6080,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩,⟨⟨Z1132,Z4691,Z1132,Z1132⟩,⟨Z1736,Z5584,Z1736,Z1736⟩,⟨Z2731,Z6356,Z2731,Z2731⟩,⟨Z3637,(R (R (R Z7127 u7 7) u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7235,(R u65 Z28 65)⟩,⟨(R Z1173 u7 7),(R Z5079 u84 84),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1815,Z5614,Z1815,Z1815⟩,⟨Z2774,Z6436,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z263 8),Z3880,Z7573,(R u8 Z263 8)⟩,⟨Z1324,Z5180,Z1324,Z1324⟩,⟨(R u39 Z2036 39),Z5739,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2958,Z6692,Z2958,Z2958⟩⟩,⟨⟨(R Z562 u76 76),Z4347,(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5387 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),Z5956,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z991,Z4551,Z991,Z991⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),(R Z6136 u7 7),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R (R Z7026 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7319 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1196,Z5099,Z1196,Z1196⟩,⟨(R u108 Z1846 108),Z5649,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u39 Z2803 39),Z6478,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4147,(R Z7635 u104 104),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1350,(R Z5323 u84 84),Z1350,Z1350⟩,⟨Z2144,Z5768,Z2144,Z2144⟩,⟨Z2988,(R Z6736 u7 7),Z2988,Z2988⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4414,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5417 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u113 Z2506 113),Z5994,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6848 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1007,Z4596,Z1007,Z1007⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨Z2645,Z6182,Z2645,Z2645⟩,⟨Z3531,(R (R (R Z7067 u7 7) u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R Z7354 u104 104),(R u65 Z115 65)⟩,⟨(R u8 Z1213 8),Z5123,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2843,Z6536,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R Z7689 u104 104),(R u65 Z440 65)⟩,⟨Z1384,(R Z5343 u84 84),Z1384,Z1384⟩,⟨Z2205,Z5799,Z2205,Z2205⟩,⟨Z3006,Z6761,Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4459,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5440,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6036,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3237 u47 47),(R Z6885 u7 7),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1111,Z4667,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2675,Z6260,Z2675,Z2675⟩,⟨Z3596,(R (R Z7110 u7 7) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3857,Z7507,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5150,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6612 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z505,(R Z4300 u84 84),Z7720,Z505⟩,⟨Z1407,(R Z5366 u84 84),Z1407,Z1407⟩,⟨(R u108 Z2270 108),Z5848,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3043,(R (R Z6805 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z932 u84 84),Z4515,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),Z6096,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3394,(R (R Z6958 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z1136,Z4715,Z1136,Z1136⟩,⟨Z1755,Z5588,Z1755,Z1755⟩,⟨Z2743,Z6378,Z2743,Z2743⟩,⟨Z3644,(R (R (R Z7144 u7 7) u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R Z7160 u7 7),(R u1 Z6 1)⟩,⟨Z1142,Z4726,Z1142,Z1142⟩,⟨Z1763,Z5598,Z1763,Z1763⟩,⟨Z2755,Z6402,Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3862,Z7518,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5156,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1975 u110 110),Z5718,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2895 49),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4310 u84 84),(R Z7733 u104 104),(R Z511 u76 76)⟩,⟨Z1412,(R Z5372 u84 84),Z1412,Z1412⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5858,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3048,(R Z6810 u104 104),Z3048,Z3048⟩⟩,⟨⟨Z959,Z4527,Z959,Z959⟩,⟨(R u93 Z1528 93),Z5474,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),(R Z6108 u7 7),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,Z6983,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7249 u104 104),(R u65 Z34 65)⟩,⟨Z1180,(R Z5086 u84 84),Z1180,Z1180⟩,⟨Z1822,Z5622,Z1822,Z1822⟩,⟨Z2779,Z6450,Z2779,Z2779⟩⟩,⟨⟨Z290,Z3885,Z7582,Z290⟩,⟨Z1333,Z5189,Z1333,Z1333⟩,⟨(R u8 Z2049 8),Z5748,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2968,(R (R Z6708 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u12 Z579 12),Z4366,(R Z7813 u104 104),(R u12 Z579 12)⟩,⟨Z1431,(R Z5401 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2335 45),Z5966,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,Z6834,Z3087,Z3087⟩⟩,⟨⟨Z996,Z4567,Z996,Z996⟩,⟨(R u29 Z1566 29),Z5507,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R Z6152 u7 7),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z7050 u7 7),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7332,(R u65 Z67 65)⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨Z1854,Z5656,Z1854,Z1854⟩,⟨Z2820,(R (R Z6492 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u8 Z365 8),Z4156,Z7649,(R u8 Z365 8)⟩,⟨Z1357,(R Z5329 u84 84),Z1357,Z1357⟩,⟨(R Z2159 u44 44),Z5776,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2994,(R Z6745 u7 7),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z711 80),Z4431,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1474 29),Z5422,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),(R Z6859 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),Z4610,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5541,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2651,Z6198,Z2651,Z2651⟩,⟨Z3542,(R Z7089 u7 7),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z126 65)⟩,⟨Z1219,Z5132,Z1219,Z1219⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2852,Z6560,Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4262 u84 84),(R Z7697 u104 104),Z459⟩,⟨Z1391,(R Z5350 u84 84),Z1391,Z1391⟩,⟨(R Z2215 u47 47),Z5806,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3026,(R Z6771 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5453,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z6056,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6901,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z1119,Z4679,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5573,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2680 u84 84),Z6286,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3617,(R Z7118 u7 7),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R (R (R Z7171 u7 7) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1146,Z4732,Z1146,Z1146⟩,⟨Z1799,Z5604,Z1799,Z1799⟩,⟨Z2764,Z6412,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7552,(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5163,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z5723,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4322,(R Z7745 u104 104),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),(R Z5378 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z5862,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,(R (R Z6817 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z980,Z4539,Z980,Z980⟩,⟨(R u93 Z1532 93),Z5479,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),(R Z6122 u7 7),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3451,Z6990,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7266 u104 104),(R u1 Z38 1)⟩,⟨Z1184,Z5090,Z1184,Z1184⟩,⟨Z1830,Z5637,Z1830,Z1830⟩,⟨Z2783,Z6458,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u72 72),Z4131,(R (R Z7604 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1341,(R Z5314 u84 84),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z5752,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6720,Z2978,Z2978⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4379,(R (R Z7842 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1443,(R Z5406 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z5980,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u108 Z3094 108),(R (R Z6838 u64 64) u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z1000,Z4580,Z1000,Z1000⟩,⟨(R u93 Z1580 93),Z5518,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,(R Z6164 u7 7),Z2626,Z2626⟩,⟨Z3498,(R Z7057 u7 7),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,Z7344,(R u65 Z71 65)⟩,⟨Z1205,Z5111,Z1205,Z1205⟩,⟨(R u108 Z1864 108),Z5662,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2834 u103 103),Z6512,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4167,(R (R (R Z7666 u64 64) u104 104) u128 128),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1362,(R Z5336 u84 84),Z1362,Z1362⟩,⟨Z2171,Z5784,Z2171,Z2171⟩,⟨Z2998,Z6751,Z2998,Z2998⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4443,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1484 93),Z5428,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6020,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6870,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4618,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u80 Z1640 80),Z5547,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2659,(R (R Z6230 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3566,(R Z7096 u7 7),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,Z7489,(R u65 Z130 65)⟩,⟨Z1229,Z5138,Z1229,Z1229⟩,⟨Z1946,Z5702,Z1946,Z1946⟩,⟨(R Z2864 u64 64),(R Z6570 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z478,(R Z4276 u84 84),(R Z7707 u104 104),Z478⟩,⟨Z1395,(R Z5356 u84 84),Z1395,Z1395⟩,⟨(R u108 Z2223 108),Z5814,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3031,(R (R Z6778 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z906,Z4491,Z906,Z906⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6064,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,(R Z6909 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1125,Z4687,Z1125,Z1125⟩,⟨Z1730,Z5581,Z1730,Z1730⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3632,(R Z7124 u7 7),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z7187 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1169 u7 7),(R Z5076 u84 84),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R Z1812 u103 103),Z5608,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2771,Z6426,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3877,Z7567,Z247⟩,⟨Z1321,Z5175,Z1321,Z1321⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5735,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2947,Z6680,Z2947,Z2947⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4334,(R (R Z7767 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z1422,(R Z5383 u84 84),Z1422,Z1422⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5872,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3067,Z6823,Z3067,Z3067⟩⟩,⟨⟨(R Z985 u84 84),Z4547,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1536 93),Z5495,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2590 49),(R Z6130 u7 7),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7291 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R Z1839 u44 44),Z5642,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u39 Z2795 39),Z6470,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z298,Z4138,(R (R Z7622 u64 64) u128 128),Z298⟩,⟨Z1347,(R Z5318 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5758,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,(R Z6732 u7 7),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4406,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u76 76),(R Z5414 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2500 49),Z5988,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6843,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1004,Z4588,Z1004,Z1004⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2640,Z6170,Z2640,Z2640⟩,⟨Z3506,(R Z7062 u7 7),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,Z7350,(R u1 Z102 1)⟩,⟨Z1210,Z5116,Z1210,Z1210⟩,⟨(R u109 Z1905 109),Z5668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),(R (R Z6530 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4179,(R (R Z7684 u64 64) u128 128),(R (R u8 Z379 8) u16 16)⟩,⟨Z1380,(R Z5340 u84 84),Z1380,Z1380⟩,⟨Z2182,Z5788,Z2182,Z2182⟩,⟨Z3003,Z6755,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4448,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),(R Z6030 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,(R (R Z6880 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1096,Z4659,Z1096,Z1096⟩,⟨(R Z1654 u128 128),Z5552,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2666,Z6248,Z2666,Z2666⟩,⟨Z3589,(R (R (R Z7106 u7 7) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3850,(R (R Z7500 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5144,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1950,Z5706,Z1950,Z1950⟩,⟨Z2870,(R (R Z6600 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z502,(R Z4287 u84 84),(R (R (R Z7711 u64 64) u104 104) u128 128),Z502⟩,⟨Z1403,(R Z5362 u84 84),Z1403,Z1403⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨Z3037,Z6800,Z3037,Z3037⟩⟩,⟨⟨Z929,Z4506,Z929,Z929⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),Z6084,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3341,(R (R Z6931 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z1133,Z4710,Z1133,Z1133⟩,⟨Z1749,Z5585,Z1749,Z1749⟩,⟨Z2734,Z6358,Z2734,Z2734⟩,⟨Z3639,(R (R Z7129 u7 7) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R (R Z7237 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1175,(R Z5081 u84 84),Z1175,Z1175⟩,⟨(R Z1817 u103 103),Z5615,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2775,Z6440,Z2775,Z2775⟩⟩,⟨⟨Z267,Z3881,Z7575,Z267⟩,⟨Z1327,Z5181,Z1327,Z1327⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5740,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2959,Z6696,Z2959,Z2959⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4354,(R (R Z7786 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨Z1426,(R Z5388 u84 84),Z1426,Z1426⟩,⟨(R u109 Z2325 109),(R Z5958 u7 7),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,Z6829,Z3080,Z3080⟩⟩,⟨⟨Z992,Z4555,Z992,Z992⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5503,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2604 113),(R (R Z6138 u7 7) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7037 u7 7),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7320,(R u65 Z63 65)⟩,⟨Z1197,Z5100,Z1197,Z1197⟩,⟨Z1847,Z5650,Z1847,Z1847⟩,⟨(R u39 Z2807 39),Z6480,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4151,Z7637,(R (R Z349 u72 72) u103 103)⟩,⟨Z1353,(R Z5324 u84 84),Z1353,Z1353⟩,⟨Z2145,Z5770,Z2145,Z2145⟩,⟨Z2989,(R Z6737 u7 7),Z2989,Z2989⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4418,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z5996,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6850,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1008,Z4599,Z1008,Z1008⟩,⟨Z1617,Z5533,Z1617,Z1617⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3533,(R Z7082 u7 7),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,Z7356,(R u65 Z116 65)⟩,⟨(R u8 Z1215 8),Z5124,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨Z2844,(R Z6538 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),Z4187,Z7691,(R u65 Z441 65)⟩,⟨Z1385,(R Z5345 u84 84),Z1385,Z1385⟩,⟨Z2209,Z5801,Z2209,Z2209⟩,⟨Z3009,(R (R Z6763 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4460,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z5444,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3255,(R Z6889 u7 7),Z3255,Z3255⟩⟩,⟨⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2676 u84 84),(R Z6262 u104 104),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3613,(R Z7112 u7 7),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3858,Z7509,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5151,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1969,Z5713,Z1969,Z1969⟩,⟨(R Z2889 u104 104),(R Z6614 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4302 u84 84),(R (R Z7722 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1408,(R Z5367 u84 84),Z1408,Z1408⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5850,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3044,Z6806,Z3044,Z3044⟩⟩,⟨⟨(R Z933 u84 84),Z4516,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1508 29),Z5469,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,Z6959,Z3395,Z3395⟩⟩,⟨⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨Z2748,Z6384,Z2748,Z2748⟩,⟨Z3649,(R (R Z7146 u7 7) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R (R (R Z7162 u7 7) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1143,Z4727,Z1143,Z1143⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨Z2757,Z6404,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3864,Z7519,(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5159,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5719,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4311 u84 84),Z7735,Z512⟩,⟨Z1413,(R Z5373 u84 84),Z1413,Z1413⟩,⟨(R u108 Z2282 108),Z5859,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3049,Z6812,Z3049,Z3049⟩⟩,⟨⟨Z960,Z4529,Z960,Z960⟩,⟨(R u93 Z1529 93),Z5475,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),(R Z6114 u7 7),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,(R Z6984 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3712,(R (R Z7256 u64 64) u128 128),Z35⟩,⟨Z1181,(R Z5087 u84 84),Z1181,Z1181⟩,⟨Z1824,Z5632,Z1824,Z1824⟩,⟨Z2780,Z6452,Z2780,Z2780⟩⟩,⟨⟨Z291,Z3886,Z7584,Z291⟩,⟨Z1335,Z5190,Z1335,Z1335⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2970,(R (R Z6712 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4370,(R (R (R Z7816 u64 64) u104 104) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1432 12),(R Z5402 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2336 45),Z5974,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u108 Z3088 108),Z6835,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨Z997,Z4574,Z997,Z997⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5512,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2615 113),(R Z6154 u7 7),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R (R (R Z7052 u7 7) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7341,(R u65 Z68 65)⟩,⟨Z1202,Z5106,Z1202,Z1202⟩,⟨(R u108 Z1858 108),Z5657,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2822,Z6496,Z2822,Z2822⟩⟩,⟨⟨(R u8 Z366 8),Z4162,(R (R Z7659 u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1358,(R Z5330 u84 84),Z1358,Z1358⟩,⟨(R Z2160 u44 44),Z5777,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2995,(R Z6746 u7 7),Z2995,Z2995⟩⟩,⟨⟨(R Z722 u110 110),Z4432,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1476 29),Z5424,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),(R Z6860 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4612,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5542,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2652,Z6210,Z2652,Z2652⟩,⟨Z3543,(R Z7091 u7 7),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7383,(R u65 Z127 65)⟩,⟨(R u8 Z1220 8),Z5134,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1940,Z5695,Z1940,Z1940⟩,⟨Z2853,Z6564,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z471 12),(R Z4266 u84 84),Z7699,(R u12 Z471 12)⟩,⟨Z1392,(R Z5352 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2217 108),Z5811,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3028,Z6773,Z3028,Z3028⟩⟩,⟨⟨Z883,Z4471,Z883,Z883⟩,⟨(R u93 Z1497 93),Z5454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z6058,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩,⟨⟨Z1121,Z4683,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5574,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3618,(R Z7119 u7 7),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R (R (R Z7172 u7 7) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1147,(R Z5073 u84 84),Z1147,Z1147⟩,⟨Z1800,Z5605,Z1800,Z1800⟩,⟨Z2768,Z6414,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R Z7556 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨(R (R u39 Z1998 39) u47 47),Z5724,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2934 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u15 Z531 15)⟩,⟨(R u12 Z1419 12),(R Z5379 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z5869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z6818,Z3054,Z3054⟩⟩,⟨⟨Z982,Z4542,Z982,Z982⟩,⟨(R u93 Z1533 93),Z5480,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),(R Z6124 u7 7),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,(R (R Z6991 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u1 Z39 1)⟩,⟨Z1186,Z5091,Z1186,Z1186⟩,⟨Z1831,Z5639,Z1831,Z1831⟩,⟨Z2785,Z6460,Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),Z4132,(R Z7608 u104 104),(R Z295 u72 72)⟩,⟨Z1343,(R Z5315 u84 84),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5754,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z6726,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4394,(R (R Z7848 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1446,(R Z5407 u84 84),Z1446,Z1446⟩,⟨(R u49 Z2490 49),Z5982,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3098 108),Z6839,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z1001,Z4583,Z1001,Z1001⟩,⟨(R u93 Z1581 93),Z5519,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3500,(R Z7058 u7 7),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7345 u104 104),Z88⟩,⟨Z1206,Z5112,Z1206,Z1206⟩,⟨(R Z1867 u104 104),Z5663,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2836 u103 103),Z6516,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4174,(R (R Z7677 u64 64) u128 128),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1368,(R Z5337 u84 84),Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z5785,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2999,Z6752,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4444,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1485 93),Z5429,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z6873 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4650,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1644 80),Z5548,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2660,(R (R Z6232 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3569,(R (R Z7099 u7 7) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3843,Z7490,Z139⟩,⟨Z1231,Z5139,Z1231,Z1231⟩,⟨Z1947,Z5703,Z1947,Z1947⟩,⟨(R Z2865 u64 64),(R Z6572 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z491,(R Z4277 u84 84),(R Z7708 u104 104),Z491⟩,⟨Z1400,(R Z5357 u84 84),Z1400,Z1400⟩,⟨(R u108 Z2224 108),Z5815,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3032,Z6793,Z3032,Z3032⟩⟩,⟨⟨Z907,Z4498,Z907,Z907⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R Z6070 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R (R Z6916 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1127,Z4688,Z1127,Z1127⟩,⟨Z1733,Z5582,Z1733,Z1733⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3633,(R Z7125 u7 7),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,Z7216,(R u65 Z26 65)⟩,⟨Z1170,(R Z5077 u84 84),Z1170,Z1170⟩,⟨(R Z1813 u103 103),Z5610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2772,Z6428,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z261 8),Z3878,(R Z7570 u104 104),(R u8 Z261 8)⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨(R u39 Z2033 39),Z5736,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2952,(R (R Z6686 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4335,(R Z7770 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1423 12),(R Z5384 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2322 109),(R Z5883 u7 7),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6824,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4548,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R u49 Z2591 49),(R Z6132 u7 7),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,Z7022,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7309,(R u1 Z44 1)⟩,⟨Z1194,Z5096,Z1194,Z1194⟩,⟨(R Z1840 u44 44),Z5647,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2796,Z6472,Z2796,Z2796⟩⟩,⟨⟨(R Z299 u72 72),Z4142,Z7630,(R Z299 u72 72)⟩,⟨Z1348,(R Z5320 u84 84),Z1348,Z1348⟩,⟨Z2133,Z5759,Z2133,Z2133⟩,⟨Z2985,(R Z6734 u7 7),Z2985,Z2985⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5415 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2502 49),Z5990,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6845,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1005,Z4594,Z1005,Z1005⟩,⟨(R u93 Z1594 93),Z5530,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2642,Z6178,Z2642,Z2642⟩,⟨Z3527,(R Z7065 u7 7),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,Z7351,(R u1 Z103 1)⟩,⟨(R u8 Z1211 8),Z5117,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1906 109),Z5669,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,(R (R Z6532 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z421 1),Z4182,(R (R Z7687 u64 64) u128 128),(R u1 Z421 1)⟩,⟨Z1381,(R Z5341 u84 84),Z1381,Z1381⟩,⟨(R Z2187 u110 110),Z5796,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3004,(R Z6756 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4454,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),(R Z6032 u7 7),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6882 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1107,Z4663,Z1107,Z1107⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨Z2668,Z6250,Z2668,Z2668⟩,⟨Z3591,(R Z7107 u7 7),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3852,Z7501,(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5146,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2873,(R Z6606 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z503,(R Z4288 u84 84),Z7718,Z503⟩,⟨Z1404,(R Z5363 u84 84),Z1404,Z1404⟩,⟨(R Z2241 u111 111),Z5842,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3038,Z6801,Z3038,Z3038⟩⟩,⟨⟨(R Z930 u84 84),Z4510,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),Z6088,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3392,Z6947,Z3392,Z3392⟩⟩,⟨⟨Z1134,Z4711,Z1134,Z1134⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨Z2736,Z6360,Z2736,Z2736⟩,⟨Z3641,(R (R (R Z7136 u7 7) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3697,(R Z7240 u104 104),(R u65 Z30 65)⟩,⟨Z1177,(R Z5082 u84 84),Z1177,Z1177⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨Z281,Z3882,Z7576,Z281⟩,⟨Z1328,Z5182,Z1328,Z1328⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5741,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2962,(R (R Z6700 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z567 12),Z4355,(R (R Z7790 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u12 Z1427 12),(R Z5389 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2326 109),(R Z5960 u7 7),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u108 Z3081 108),Z6830,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨(R u29 Z1557 29),Z5504,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),(R (R Z6140 u7 7) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z7041 u7 7),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7321,(R u65 Z64 65)⟩,⟨Z1198,Z5101,Z1198,Z1198⟩,⟨Z1848,Z5651,Z1848,Z1848⟩,⟨Z2815,Z6484,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4152,Z7638,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1354,(R Z5325 u84 84),Z1354,Z1354⟩,⟨Z2156,Z5772,Z2156,Z2156⟩,⟨Z2990,(R (R Z6740 u7 7) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4422,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z5419,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),(R Z5998 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6853,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1009,Z4606,Z1009,Z1009⟩,⟨(R Z1627 u16 16),Z5536,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2648,Z6186,Z2648,Z2648⟩,⟨Z3536,(R Z7083 u7 7),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R (R Z7361 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1216,Z5125,Z1216,Z1216⟩,⟨Z1930,Z5676,Z1930,Z1930⟩,⟨Z2846,Z6548,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),(R Z4253 u84 84),Z7692,(R u65 Z446 65)⟩,⟨Z1386,(R Z5346 u84 84),Z1386,Z1386⟩,⟨(R (R Z2210 u44 44) u47 47),Z5803,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3012,Z6768,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5445,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z6048,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6890 u7 7),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z1116,Z4671,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2677 u84 84),Z6270,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3614,(R Z7114 u7 7),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3859,(R (R Z7511 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1254,Z5153,Z1254,Z1254⟩,⟨(R (R Z1971 u104 104) u110 110),Z5714,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6616 u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4304 u84 84),Z7723,(R Z507 u76 76)⟩,⟨Z1409,(R Z5369 u84 84),Z1409,Z1409⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5851,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3045,Z6807,Z3045,Z3045⟩⟩,⟨⟨Z934,Z4518,Z934,Z934⟩,⟨(R u29 Z1509 29),Z5470,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,Z6971,Z3397,Z3397⟩⟩,⟨⟨Z1138,Z4722,Z1138,Z1138⟩,⟨Z1760,Z5592,Z1760,Z1760⟩,⟨Z2749,Z6392,Z2749,Z2749⟩,⟨Z3651,(R (R Z7150 u7 7) u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R (R (R Z7166 u7 7) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1144,Z4730,Z1144,Z1144⟩,⟨(R u39 Z1770 39),Z5601,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2762,Z6406,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R Z7521 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5161,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),Z5721,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2927 113),Z6660,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4314,(R (R Z7740 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1414,(R Z5375 u84 84),Z1414,Z1414⟩,⟨(R u112 (R u108 Z2285 108) 112),Z5860,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3050,Z6813,Z3050,Z3050⟩⟩,⟨⟨Z962,Z4531,Z962,Z962⟩,⟨(R u93 Z1530 93),Z5477,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),(R Z6118 u7 7),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3437,Z6986,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z7257 u104 104),(R u1 Z36 1)⟩,⟨Z1182,Z5088,Z1182,Z1182⟩,⟨Z1825,Z5634,Z1825,Z1825⟩,⟨Z2781,Z6454,Z2781,Z2781⟩⟩,⟨⟨Z292,(R Z4126 u84 84),Z7585,Z292⟩,⟨Z1336,Z5191,Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5750,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,(R Z6713 u7 7),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4374,(R (R (R Z7817 u64 64) u104 104) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1433 12),(R Z5404 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2337 45),Z5976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u108 Z3092 108),Z6836,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z998,Z4575,Z998,Z998⟩,⟨(R u29 Z1568 29),Z5515,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R Z6156 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7055 u7 7),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R (R Z7342 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1203,Z5108,Z1203,Z1203⟩,⟨(R u108 Z1859 108),Z5659,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2828,Z6500,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z369 8),Z4163,(R Z7661 u104 104),(R u8 Z369 8)⟩,⟨Z1359,(R Z5331 u84 84),Z1359,Z1359⟩,⟨(R Z2162 u44 44),Z5778,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2996,(R (R (R Z6747 u7 7) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4434,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z6862 u64 64) u104 104) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4615,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5544,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2653,Z6212,Z2653,Z2653⟩,⟨Z3547,(R (R (R Z7094 u7 7) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R Z7387 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),Z5135,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨Z2856,(R (R Z6566 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z472 12),(R Z4270 u84 84),(R (R Z7704 u64 64) u128 128),(R u12 Z472 12)⟩,⟨Z1393,(R Z5353 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2218 108),Z5812,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3029,Z6774,Z3029,Z3029⟩⟩,⟨⟨Z894,Z4478,Z894,Z894⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),Z6060,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩,⟨⟨Z1122,Z4684,Z1122,Z1122⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3619,(R (R Z7120 u7 7) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z7178,(R u65 Z23 65)⟩,⟨Z1148,(R Z5074 u84 84),Z1148,Z1148⟩,⟨Z1801,Z5606,Z1801,Z1801⟩,⟨Z2769,(R Z6418 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7564,(R u65 Z239 65)⟩,⟨Z1307,Z5172,Z1307,Z1307⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z5732,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2942,(R (R Z6672 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4330,(R (R Z7758 u64 64) u128 128),Z554⟩,⟨Z1420,(R Z5380 u84 84),Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z5870,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3056,Z6820,Z3056,Z3056⟩⟩,⟨⟨(R Z983 u84 84),Z4543,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1534 93),Z5488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),(R Z6126 u7 7),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,(R (R Z7000 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7278,(R u1 Z41 1)⟩,⟨Z1187,Z5092,Z1187,Z1187⟩,⟨Z1834,Z5640,Z1834,Z1834⟩,⟨Z2787,(R Z6462 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z4134,(R (R (R Z7611 u64 64) u104 104) u128 128),(R Z296 u72 72)⟩,⟨Z1344,(R Z5316 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z5755,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R (R Z6730 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4398,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1452,(R Z5412 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2495 49),Z5984,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3100 u128 128),(R Z6840 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1002,Z4584,Z1002,Z1002⟩,⟨(R u93 Z1583 93),Z5521,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2633,(R (R (R Z6167 u7 7) u64 64) u128 128),Z2633,Z2633⟩,⟨Z3501,(R Z7059 u7 7),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7348,(R u1 Z91 1)⟩,⟨(R u8 Z1207 8),Z5113,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R Z2837 u103 103),Z6520,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4175,(R (R Z7681 u64 64) u128 128),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1369,(R Z5338 u84 84),Z1369,Z1369⟩,⟨(R u108 Z2177 108),Z5786,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3000,Z6753,Z3000,Z3000⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4446,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1486 93),Z5430,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3208 u110 110) u128 128),Z6875,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z1091,Z4651,Z1091,Z1091⟩,⟨(R u80 Z1646 80),Z5549,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2662,Z6238,Z2662,Z2662⟩,⟨Z3572,(R Z7101 u7 7),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3845,Z7495,Z141⟩,⟨Z1236,Z5141,Z1236,Z1236⟩,⟨Z1948,Z5704,Z1948,Z1948⟩,⟨(R Z2866 u64 64),Z6580,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z492,(R Z4280 u84 84),(R Z7709 u104 104),Z492⟩,⟨Z1401,(R Z5359 u84 84),Z1401,Z1401⟩,⟨(R u108 Z2225 108),Z5839,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3034,Z6794,Z3034,Z3034⟩⟩,⟨⟨Z926,Z4502,Z926,Z926⟩,⟨(R u29 Z1502 29),Z5461,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R Z6072 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z6921,Z3337,Z3337⟩⟩,⟨⟨Z1128,Z4690,Z1128,Z1128⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨(R u113 Z2726 113),Z6354,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3635,(R Z7126 u7 7),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7227,(R u65 Z27 65)⟩,⟨(R Z1172 u7 7),(R Z5078 u84 84),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R Z1814 u103 103),Z5611,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2773,Z6432,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z262 8),Z3879,Z7572,(R u8 Z262 8)⟩,⟨Z1323,Z5179,Z1323,Z1323⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5737,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2956,(R (R Z6688 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4343,(R Z7773 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨Z1424,(R Z5386 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z5954,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6825,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z990,Z4550,Z990,Z990⟩,⟨(R u29 Z1554 29),Z5497,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),(R Z6134 u7 7),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7318,(R u1 Z45 1)⟩,⟨Z1195,Z5098,Z1195,Z1195⟩,⟨(R Z1842 u44 44),Z5648,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u39 Z2797 39),Z6476,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4146,(R (R Z7632 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1349,(R Z5321 u84 84),Z1349,Z1349⟩,⟨Z2136,Z5760,Z2136,Z2136⟩,⟨Z2987,(R Z6735 u7 7),Z2987,Z2987⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4411,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5416 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u49 Z2505 49),Z5992,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1006,Z4595,Z1006,Z1006⟩,⟨(R Z1604 u79 79),Z5531,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2644,Z6180,Z2644,Z2644⟩,⟨Z3528,(R Z7066 u7 7),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R (R Z7352 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1212,Z5121,Z1212,Z1212⟩,⟨(R Z1920 u103 103),Z5670,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2841,Z6534,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4183,Z7688,(R u65 Z434 65)⟩,⟨Z1383,(R Z5342 u84 84),Z1383,Z1383⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨Z3005,Z6758,Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4458,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1108,Z4664,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2671,Z6258,Z2671,Z2671⟩,⟨Z3595,(R Z7109 u7 7),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,Z7506,(R u12 Z161 12)⟩,⟨(R Z1251 u72 72),Z5148,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2879,(R Z6608 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z504,(R Z4298 u84 84),Z7719,Z504⟩,⟨Z1406,(R Z5364 u84 84),Z1406,Z1406⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5847,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3042,Z6802,Z3042,Z3042⟩⟩,⟨⟨(R Z931 u84 84),Z4514,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1506 29),Z5466,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),Z6092,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3393,Z6948,Z3393,Z3393⟩⟩,⟨⟨Z1135,Z4714,Z1135,Z1135⟩,⟨Z1751,Z5587,Z1751,Z1751⟩,⟨Z2742,Z6362,Z2742,Z2742⟩,⟨Z3642,(R (R Z7137 u7 7) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R (R Z7247 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1178,(R Z5084 u84 84),Z1178,Z1178⟩,⟨Z1819,Z5619,Z1819,Z1819⟩,⟨Z2777,(R (R Z6446 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z282,Z3883,(R (R Z7577 u64 64) u128 128),Z282⟩,⟨Z1329,Z5187,Z1329,Z1329⟩,⟨(R u8 Z2043 8),Z5742,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z568 12),Z4358,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u12 Z568 12)⟩,⟨(R u12 Z1429 12),(R Z5399 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5962,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3082,(R Z6831 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z994,Z4562,Z994,Z994⟩,⟨(R u29 Z1564 29),Z5505,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6146 u7 7),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z7042 u7 7),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7330,(R u65 Z65 65)⟩,⟨Z1199,Z5102,Z1199,Z1199⟩,⟨(R u108 Z1852 108),Z5653,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2817,Z6488,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4154,Z7641,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1355,(R Z5326 u84 84),Z1355,Z1355⟩,⟨(R Z2157 u44 44),Z5773,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2991,(R Z6742 u7 7),Z2991,Z2991⟩⟩,⟨⟨(R Z696 u13 13),Z4426,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1470 29),Z5420,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),(R Z6000 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,(R (R Z6855 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1042,Z4607,Z1042,Z1042⟩,⟨(R Z1628 u64 64),Z5538,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2649,Z6188,Z2649,Z2649⟩,⟨Z3538,(R Z7084 u7 7),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R (R Z7369 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u8 Z1217 8),Z5128,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1935,Z5677,Z1935,Z1935⟩,⟨Z2847,Z6552,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u84 84),Z7694,(R u65 Z447 65)⟩,⟨Z1388,(R Z5348 u84 84),Z1388,Z1388⟩,⟨(R (R Z2211 u44 44) u47 47),Z5804,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z6052,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3259 u128 128),(R (R Z6893 u7 7) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1117,Z4672,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5568,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2678 u84 84),Z6272,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3615,(R Z7116 u7 7),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3860,Z7516,(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z5154,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5715,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6620 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4306 u84 84),(R (R Z7731 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1410,(R Z5370 u84 84),Z1410,Z1410⟩,⟨(R u108 Z2276 108),Z5852,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3046,Z6808,Z3046,Z3046⟩⟩,⟨⟨Z936,Z4519,Z936,Z936⟩,⟨(R u29 Z1510 29),Z5471,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2574,(R Z6102 u7 7),Z2574,Z2574⟩,⟨Z3399,(R (R Z6981 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z1139,Z4723,Z1139,Z1139⟩,⟨Z1761,Z5594,Z1761,Z1761⟩,⟨Z2750,(R (R Z6398 u64 64) u128 128),Z2750,Z2750⟩,⟨Z3652,(R (R (R (R Z7151 u7 7) u64 64) u104 104) u128 128),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33878 ok33878)
