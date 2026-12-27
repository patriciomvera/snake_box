import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1153029267752779812) (lf 57349)) (node (lf 30239724199943) (lf 1144013272338382900) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441922748) (lf 7896161313535881281566) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1130538757407031332) (lf 15906676933) (lf 15906676933))) (node (node (lf 747680011046158471) (lf 3457357) (lf 140753326932024) (lf 747680011046158471)) (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1135001672419442732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 130852286480454) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839052823) (lf 698139315229851656) (lf 5839052823) (lf 5839052823)) (node (lf 66528440148023) (lf 1153012773199069192) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 221195) (lf 918823944785068062) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 139654889193596) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 1153052356020912142) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1138823) (lf 3227941) (lf 91264163184678) (lf 1138823)) (node (lf 8486322024707362447522) (lf 105557948653632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 9150359772062875484200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3514795) (lf 9076734940747651481668) (lf 9597722763)) (node (lf 1062952877763674252) (lf 10469572636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 9297978767246163886132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893009) (lf 1107999867945271376) (lf 893009) (lf 893009))) (node (node (lf 12147925139) (lf 1597512) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 123157382692916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510256201) (lf 1062934733338279944) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323383) (lf 1044909887320539144) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960965571011592206) (lf 92363809120296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 7822203199355556839452) (lf 4362575925) (lf 4362575925)) (node (lf 6510321745) (lf 1130531059751780372) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002337) (lf 1044916484390305812) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 1098969576328708134) (lf 2483200005)) (node (lf 2751766537) (lf 117660831105096) (lf 2751766537) (lf 2751766537)) (node (lf 4899528773) (lf 963862685005971496) (lf 4899528773) (lf 4899528773)) (node (lf 136355080077480) (lf 130852286480440) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 9887797121271134789636) (lf 3277173) (lf 1099005860212703302) (lf 9887797121271134789636)) (node (lf 131404458746023) (lf 116558836432926) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 9298167919530025418806) (lf 6510223437) (lf 6510223437)) (node (lf 66528305913909) (lf 1130537662727225452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 66528306077753) (lf 738667309400621068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843393) (lf 1135001675037114412) (lf 1843393) (lf 1843393)) (node (lf 16980091061) (lf 756691603649003550) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 1130511268676403222) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1107967979624529942) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 140750642249784) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416009) (lf 9372062974519473537064) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 1130533261996294212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750407) (lf 3359103) (lf 1153056760107286632) (lf 25840603750407)) (node (lf 532525) (lf 136350717116456) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 963886874261880904) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 6124994647185017716744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 85766739353628) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 138552156323916) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1107970729880502284) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 1153055654421626892) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1116988376039227438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 7895990176750040891422) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 90170355810340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 747687702794911780) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 140748494782500) (lf 90119)) (node (lf 88859811084653856798556166) (lf 918834390481076278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 9150548917749667250206) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 137999849816102) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152082650513412) (lf 3277145) (lf 1108019656671526968) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 1135043453861691459) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 9298113870836938735660) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 135250333057094) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 12080021539) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254830145746) (lf 747682759421771784) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775538391) (lf 1044909887320424456) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269899) (lf 963859941058854942) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 9150296715071022415900) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 738671707447132180) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1071947978161717286) (lf 1204363)) (node (lf 1384489) (lf 954868685058244672) (lf 1384489) (lf 1384489)) (node (lf 1026937276964839618) (lf 783718698971414568) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 140748629696550) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3228003) (lf 1153049061109858372) (lf 13624270987)) (node (lf 3154468903) (lf 123155772080156) (lf 3154468903) (lf 3154468903)) (node (lf 16040730767) (lf 1116991671688036404) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 1062977065811017832) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 13691805772) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 12691900407449786155080) (lf 1098963530357309448) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957968363702) (lf 8560226073697495678984) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546511) (lf 783720904101576748) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 9150404801462079504412) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1098963531162615828) (lf 17248821471) (lf 17248821471)) (node (lf 141304358772929) (lf 9076861015148939018260) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1153035864956862502) (lf 9463472261)) (node (lf 57727112224777) (lf 139646433034307) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1144006672785145896) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 135247849521179) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3309943) (lf 140753461166150) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 138549069316126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1008911876090298432) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 1130538762238869612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 137998104985612) (lf 1728715) (lf 1728715)) (node (lf 141303956300021) (lf 1153012773467504652) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 352291) (lf 810743601377476654) (lf 352291) (lf 352291)) (node (lf 9298023808193998979228) (lf 9150341752166807830558) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990885) (lf 1044920335768289302) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 1153029266813255702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 130849266253880) (lf 1543626759)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 7527082324569524437036) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1215997190170861578) (lf 3506559) (lf 1153055660864077932) (lf 1215997190170861578)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1144050653250650184) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 738665109437841416) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 954870333855924252) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 738668407972724750) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 819754092724666420) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 7527082316872943042590) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 90170355925028) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 9002758795676143108132) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 9076734923155465437220) (lf 548875)) (node (lf 127005338443943) (lf 1008906383028650038) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 137999849930790) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520455) (lf 3391835) (lf 1062957271447289924) (lf 11342520455)) (node (lf 59926403915789) (lf 1144052852273938499) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 819750794525327406) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 17181925446) (lf 7449976937) (lf 7449976937))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 138550143057966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135254830145686) (lf 882790748243132424) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204444672183) (lf 1107960283043135496) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478164998020038606860) (lf 1134996726899245086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 7527028272577902870556) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1130494775867523092) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 7231871355800711905300) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3309863) (lf 882796791127900198) (lf 1089541)) (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 7822239234749645635624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 10402447416) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740957888517) (lf 3211625) (lf 1153055658179723332) (lf 24740957888517)) (node (lf 7449468943) (lf 92369580261406) (lf 7449468943) (lf 7449468943)) (node (lf 122059750981774) (lf 864791188845625398) (lf 122059750981774) (lf 122059750981774)) (node (lf 16577880243) (lf 1099005862830047336) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 14228676692) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248956272712) (lf 140746615382024) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372058511608756486326) (lf 9076861008551869251592) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191210140077751713934) (lf 107213927022636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 954848888547246108) (lf 8389107757) (lf 8389107757)) (node (lf 17248821457) (lf 140754333892628) (lf 17248821457) (lf 17248821457)) (node (lf 141303956119745) (lf 7231862349700968775702) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 9003083055948826001446) (lf 10000375941)) (node (lf 57728185999369) (lf 963882483530252364) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 9298077839840896450600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 17181925432) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3187075) (lf 9003056057440805912656) (lf 774704907278172292)) (node (lf 3154485289) (lf 98967321215016) (lf 3154485289) (lf 3154485289)) (node (lf 14430134419) (lf 9150539929242110165056) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 140753461534830) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777044239291965446) (lf 17047249022) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220161174) (lf 15033172040) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 936833944040112140) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284712) (lf 7674728317161321299980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1400995) (lf 878307492130979886) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 9076734915458884042774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1044949469739221048) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1008923977362178134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 819749695013699628) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 140750642700356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 9371909876321398472788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 7231871349203642138632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026205551422750854) (lf 774708756708950046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511308765289750364200) (lf 136353804124246) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832804045) (lf 137998239203342) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 1153011674090078222) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113757855906) (lf 918833285130903604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 9297969747952281223198) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 90164651556900) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1153051257985663012) (lf 1138821)) (node (lf 100617059360903) (lf 1135007169977540662) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 774711499716657192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3375457) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 954858784151896110) (lf 121509793800333) (lf 121509793800333)) (node (lf 909417) (lf 1130533262801600592) (lf 909417) (lf 909417))) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460773) (lf 12080185396) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 936833943771676680) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421719) (lf 8560172030501967134728) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572181645) (lf 810740295393411107) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 7527046286976412385308) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 1130511268542185492) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 140747420925972) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 936839987327451174) (lf 4630585349)) (node (lf 31338833174537) (lf 112163272884296) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 9371765736944066543656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425576) (lf 127553751547960) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797112474035109892) (lf 3162479) (lf 1098992666072973382) (lf 9887797112474035109892)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783528078) (lf 1144014369366540342) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329415253) (lf 140754334580840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 139650191573046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 698136016963354636) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 6051171644292049518604) (lf 8121147497) (lf 8121147497))) (node (node (lf 15101075615) (lf 963864889196724268) (lf 15101075615) (lf 15101075615)) (node (lf 12953559197) (lf 9298113862040845713436) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 1130494776001740822) (lf 827459) (lf 827459)) (node (lf 1157564759124213952) (lf 9076536757075279380502) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1153055656166457382) (lf 13221666949)) (node (lf 128104447385737) (lf 1144026463994478659) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 9150548923247225389096) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1130517868833275972) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 1153051260938453072) (lf 7527046286980775231620)) (node (lf 385065) (lf 112161460944936) (lf 385065) (lf 385065)) (node (lf 5704933397) (lf 9371954901322555981888) (lf 5704933397) (lf 5704933397)) (node (lf 134706483601589) (lf 1152999579059339272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1130533258238197772) (lf 6510321741) (lf 6510321741)) (node (lf 140754200461544) (lf 9002947933666353479692) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 88253503491431971867082756) (lf 918841538044854318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 6715398556030482104350) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1130538756467507222) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1153051257046138902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 1107999865461932088) (lf 11208302727)) (node (lf 11745452171) (lf 1135024766928781398) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 8265006130714777223212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 127553751547974) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 11275624488) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 136350985551916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 137999715434523) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8707610875103090622472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220745) (lf 864780749256523806) (lf 1220745) (lf 1220745)) (node (lf 499763) (lf 138553498501216) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 936833944174329870) (lf 14832738461) (lf 14832738461)) (node (lf 141304224653533) (lf 1153029266276384782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 1008913530995081268) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 7822284265248361283614) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645)) (node (lf 3424531) (lf 1107975676205924388) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 936838887815823396) (lf 90117)) (node (lf 56628540203047) (lf 1144013269854871604) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 9150539910550412492830) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 140748495478820) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3490125) (lf 1099009158747635768) (lf 1122313)) (node (lf 3020251173) (lf 1135030264486920288) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 7822338316140471222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 138004682096710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 105564793733166) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667543) (lf 698140414741495816) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 882780298319167496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286299) (lf 918821190502998046) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 6198817663272125448220) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 1153056754067488782) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204359) (lf 3260709) (lf 936839987327336486) (lf 1204359)) (node (lf 8486285992611741450374) (lf 107215269199936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 9297933724652820332584) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3539297) (lf 1153035866970128452) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 864790089333997620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 1130538760359821392) (lf 860241) (lf 860241))) (node (node (lf 14295408787) (lf 13690830883) (lf 14295408787) (lf 14295408787)) (node (lf 1098977826827436180) (lf 136351522422836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967253) (lf 1130533257969762312) (lf 8120967253) (lf 8120967253)) (node (lf 140204310192311) (lf 1062924286098456584) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399830) (lf 107213658587176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 9297942725255005323292) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1062934734143586324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 140747421040660) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 1107976775717666854) (lf 4630683653)) (node (lf 7046766629) (lf 136347495497795) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 1008898681950765096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 138004682096696) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3309941) (lf 140753058463814) (lf 95118293049483)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 918839882200711232) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 1108015258624950299) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 123158187999296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 747682759690207244) (lf 1827019) (lf 1827019)) (node (lf 8121131065) (lf 8707601870102859120652) (lf 8121131065) (lf 8121131065))) (node (node (lf 123158188507292) (lf 1135014320024813612) (lf 123158188507292) (lf 123158188507292)) (node (lf 12684992669) (lf 7527028273677414498334) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 85222218055702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 140747555143702) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 114354578571320) (lf 1543577607)) (node (lf 127554691580040) (lf 1117009266760155220) (lf 127554691580040) (lf 127554691580040)) (node (lf 57729796874249) (lf 9372080988917983051816) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1071964473856475204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 9076870070726705397868) (lf 9961448981879698046982)) (node (lf 532521) (lf 138549740404776) (lf 532521) (lf 532521)) (node (lf 134704470319301) (lf 1117010363385823304) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 675614715594063880) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642887) (lf 107212853280796) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 139651667968076) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 140747891376140) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 6051198666989325418510) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 9297942726354516951070) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 137999715598372) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 8560226089090658467876) (lf 155655)) (node (lf 88859811120682653817520134) (lf 918834384642531382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 9371909846634584522782) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3293529) (lf 140753863868472) (lf 9740205152082650513412)) (node (lf 3020201997) (lf 1144050655733727352) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871749) (lf 9371900847131911159852) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 138005219033158) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 122060220809366) (lf 1130494775062216712) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775538359) (lf 1062924286098341896) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 6346436651858344083484) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 738675560972320788) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 7674584206371291693076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1098969576328593446) (lf 1335435)) (node (lf 2751782949) (lf 963875879145463872) (lf 2751782949) (lf 2751782949)) (node (lf 954875284410613892) (lf 810740296735686696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 140754334040102) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 9076861041537218084932) (lf 7453250302387237781643)) (node (lf 3154468879) (lf 136349911810076) (lf 3154468879) (lf 3154468879)) (node (lf 16040681615) (lf 1144013269854912564) (lf 16040681615) (lf 16040681615)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 14227767331) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 12214403126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145634376) (lf 1130537656016338952) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968232630) (lf 8707800026287440527368) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12819095703) (lf 878297596391964716) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 864776895194464284) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130537656821645332) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224751841) (lf 1153055654958497812) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 1153049059096592422) (lf 10000343173)) (node (lf 3825541129) (lf 139651063988296) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 7822338313941447966760) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 135250333057080) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3342711) (lf 140753863868486) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 139648580960286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 1116998268757803072) (lf 16309199059) (lf 16309199059)) (node (lf 112434676543674628493180980) (lf 140754334613612) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10256777031044682629126) (lf 17046683683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 13690830920) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 76970512023564) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 810743594935025710) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 9297915704756752678942) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130531059885998102) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 936831191234428950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 134148203790392) (lf 2617368583)) (node (lf 7181017131) (lf 1144030864524427348) (lf 7181017131) (lf 7181017131)) (node (lf 1679563) (lf 7822230229749414133804) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 1107993270875504708) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997190170861574) (lf 3539327) (lf 1153056760375722092) (lf 1215997190170861574)) (node (lf 3691405331) (lf 100067101294636) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 9150539935839179931724) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 7674584199774221926408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 1008913529384468508) (lf 118208171532423) (lf 118208171532423)) (node (lf 66524816023593) (lf 138552693194836) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 738668412469018638) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 738668408912248846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 864790088998453300) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 7822230222052832739358) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 137999715713060) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 9076545771971115532324) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3359007) (lf 1153035864822644772) (lf 548883)) (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 6420241649148895789096) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520453) (lf 3490139) (lf 1098986069003124804) (lf 11342520453)) (node (lf 130303739125925) (lf 86871887822876) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 1044949473161969744) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 140746615619592) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663780156267462668) (lf 1144003926154002462) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 7895963154052764991516) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 85222083723284) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 9076545763175022510100) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 872488965) (lf 3326247) (lf 7674728331454972461094) (lf 872488965)) (node (lf 3825541159) (lf 1144019866924638272) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 7896026211044618059816) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 16844898360) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143932933) (lf 3260777) (lf 1153056757691367492) (lf 42333143932933)) (node (lf 25841409253391) (lf 94568603549726) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855844003982) (lf 7822284278442500816950) (lf 130855844003982) (lf 130855844003982)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670933) (lf 14362001443) (lf 14295670933) (lf 14295670933)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 140747891343368) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1153051256106614792) (lf 2039929) (lf 2039929))) (node (node (lf 1302685) (lf 918828892922937388) (lf 1302685) (lf 1302685)) (node (lf 8389107741) (lf 1116978477548503068) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 738675561106538518) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124410592) (lf 738672806958759958) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076870032243798425638) (lf 11074117765)) (node (lf 92919941079177) (lf 1008918479804039244) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416069) (lf 9371864816135868874792) (lf 5436416069) (lf 5436416069)) (node (lf 8389501035) (lf 107762541969476) (lf 8389501035) (lf 8389501035))) (node (node (lf 918820095354028164) (lf 3219847) (lf 1153049061915164752) (lf 918820095354028164)) (node (lf 4362461229) (lf 100066832859176) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 9371900858127027437632) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 140754334679156) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84023517546408279781031942) (lf 734173611149213724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986125593821334) (lf 16643981384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 1044920335097200652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200477940) (lf 140746884169740) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1466531) (lf 95668450951214) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1153035863883120662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 1062963868517138488) (lf 4765048839)) (node (lf 11745468587) (lf 1117010366271782998) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 7822239236948668891180) (lf 1663115) (lf 1663115)) (node (lf 1135037413930401964) (lf 140754334285892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9372062998708729348180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618382004) (lf 747672309632122888) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237141) (lf 783715955963707422) (lf 1237141) (lf 1237141)) (node (lf 11511308769138242404392) (lf 138552827412566) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353237) (lf 882790748645785614) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 1153012773601722382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412490009117514285188) (lf 954862087988478004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 9150404802561591132190) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 936838887815708708) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1153052357497307172) (lf 1204357)) (node (lf 127005875364007) (lf 1144014371850010678) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 7527046293573482151976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 1062940781927301158) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3408225) (lf 8707800059272789360708) (lf 2885787659)) (node (lf 846771849111306380) (lf 98966515908636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 963865983540854830) (lf 130305886822541) (lf 130305886822541)) (node (lf 909393) (lf 1130534362313244752) (lf 909393) (lf 909393))) (node (node (lf 46732801187861) (lf 589859) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 1130517864806744072) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421687) (lf 9076680864566774104072) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414155484147122316) (lf 819747494782369827) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 7822194192156302082076) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 85222083837972) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 882786895523250196) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1044926379994955814) (lf 1409392645)) (node (lf 57728185999399) (lf 116561319460936) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 864783492264230952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 138004279394360) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 1107999865461932102) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 9150539923744552026166) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 1071986461069115419) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136283269) (lf 15033172003) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 12885491776) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 698139315498287116) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 6051198665889813790732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1581213) (lf 963864884029186092) (lf 1581213) (lf 1581213)) (node (lf 16980123837) (lf 6346436652957855711262) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 85222217941014) (lf 827427) (lf 827427)) (node (lf 1157564758855778496) (lf 1153011674626949142) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 107756837699640) (lf 13221798021)) (node (lf 92919873962120) (lf 1144026468625399884) (lf 92919873962120) (lf 92919873962120)) (node (lf 4899512329) (lf 9298122875837170237480) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 1044942876092203076) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 3441021) (lf 1153055658985029712) (lf 918828892453707908)) (node (lf 532527) (lf 116559507521576) (lf 532527) (lf 532527)) (node (lf 7852433477) (lf 9372081002112122585152) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 6124985639985762959368) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546503) (lf 810737553593761820) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813353) (lf 117661435084876) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 1071941932861472780) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 9076861010750892507148) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044227608610) (lf 954858789453594670) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 7084333437505344225310) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 140754333909014) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1153052356557783062) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 140751447654456) (lf 10134610055)) (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 918828887084433452) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 138004279394374) (lf 8523735147) (lf 8523735147))) (node (node (lf 783713206178758790) (lf 13087604776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 698134917183275016) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 10067542152) (lf 89620801454110) (lf 10067542152) (lf 10067542152)) (node (lf 417835) (lf 139653010145376) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 1044920335231418382) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 140747018387470) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 30239724216359) (lf 1116991674574110772) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7896071241543333707806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1098968477287219236) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 140748494667812) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 1044925280483328036) (lf 155653)) (node (lf 88858040197222780681601030) (lf 100066497462326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 9298113863140357341214) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 140754334023716) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188972292462395396) (lf 3178841) (lf 1108016358136594488) (lf 1188972292462395396)) (node (lf 7315234859) (lf 1144037461594194016) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 9298077842039919706156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 134150821412934) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 11677532206) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 74771488768008) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1302683) (lf 918841536971112478) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 6346391615862070296604) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1098963530759962638) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 6051207677487115059220) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3309861) (lf 1044926379994841126) (lf 1335431)) (node (lf 8486322021408760414342) (lf 918839888039215168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9371720700947792756776) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1107976778201088038) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3162467) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 1062952877763625100) (lf 116558702215196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027415695) (lf 918833285130944564) (lf 14027415695) (lf 14027415695)) (node (lf 1990771) (lf 140751448268880) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120868937) (lf 1071941932593037320) (lf 8120868937) (lf 8120868937)) (node (lf 135805189939383) (lf 1098953083654291464) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399822) (lf 954870334661230632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 9371729701549977747484) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1130533258775068692) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358969569) (lf 9002947938064399990804) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 140748629000230) (lf 4630814725)) (node (lf 31338833158153) (lf 138546787188803) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1116985074618269736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 134150821412920) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 3252619) (lf 1108015258624950342) (lf 112710479093899)) (node (lf 855780147877691534) (lf 123155906297886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206733) (lf 954868679756546112) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 1108015261108060268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 136352327729216) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1130494775330652172) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 1153011673955860492) (lf 8121032761) (lf 8121032761))) (node (node (lf 303139) (lf 1144008874291871788) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 7822176178857304195102) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 137998776188950) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 882787995034877974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 127550328717368) (lf 2617319431)) (node (lf 127554691563656) (lf 1117009268907638868) (lf 127554691563656) (lf 127554691563656)) (node (lf 7047028745) (lf 783720897994670124) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590605) (lf 1130534361507938372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215988393071165446) (lf 3408255) (lf 1153052362329145452) (lf 1215988393071165446)) (node (lf 1369129474180087848) (lf 139649252048936) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 117112149942421) (lf 1135024762163740744) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 1153003977105915912) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429905047) (lf 918820090991370268) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 140754333827084) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 6051207674188580175886) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 1144009973803499566) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 9371729702649489375262) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3440925) (lf 8781587017975575740452) (lf 548871)) (node (lf 100617059377319) (lf 954863187500105782) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130511269750145062) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989886728839174) (lf 3342681) (lf 936856480001867844) (lf 1188989886728839174)) (node (lf 7315234853) (lf 1144050653250650179) (lf 7315234853) (lf 7315234853)) (node (lf 112713566560397) (lf 9371909854331165917228) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 17181139014) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 85221278416904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 1071931485487300616) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10478164980977407000588) (lf 1116982328389730334) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 6715371533333206204444) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1130493676355878932) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 8707601874500905631764) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3227943) (lf 1107976775717552166) (lf 1335443)) (node (lf 31338833174565) (lf 1116998268757762112) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 7527082322370501181480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032777) (lf 107762541953080) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 3424615) (lf 1153051260133146692) (lf 1155085)) (node (lf 3154436111) (lf 138548935098396) (lf 3154436111) (lf 3154436111)) (node (lf 16040845455) (lf 9298077846437966217268) (lf 16040845455) (lf 16040845455)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 14228414548) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796951) (lf 112162400469046) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956272724) (lf 1107970729612066824) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9150697582724241866934) (lf 1153035862943596552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14966579351) (lf 810742501865848876) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 7822284264148849655836) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1130538756333289492) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751809) (lf 6125057705276382412822) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 9076861025044543668262) (lf 11074084997)) (node (lf 7046897705) (lf 954875282128011340) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 7896125290236420390952) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 138005219033144) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3424633) (lf 140753998102598) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 94569274638376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 1135012667535720512) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187076642734132) (lf 1099009161364930670) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10256777044239291965458) (lf 17046986878) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 855784546461073558) (lf 14227767368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 85221546967052) (lf 1728667) (lf 1728667)) (node (lf 141303956300009) (lf 1098955282677432332) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 9371702681051725103134) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1062934734277804054) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1044917583901933590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 135247849635896) (lf 4764852231)) (node (lf 3154468875) (lf 1144030862041055299) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 9150395803058917769260) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 1130538759554515012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911371) (lf 10940022812) (lf 9076897093423981297774) (lf 96217938911371)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 9150548947436481200212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1153011673687425032) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 1144003926019784732) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616424) (lf 139652204838996) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 8560027918612425900046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499013) (lf 98966985834548) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 7896017198347805163550) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1044925283906158628) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 1153012775078117412) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 1153049058962374692) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1116992774085738550) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 6641602578033813061672) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 92368171745412) (lf 3539291) (lf 1107993268392083524) (lf 92368171745412)) (node (lf 103915460010125) (lf 92369446043676) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 9150404811357684154414) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 1130531063778312272) (lf 909421) (lf 909421))) (node (node (lf 46731190509587) (lf 12885426211) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 85221278531592) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 882780298453483528) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537312397) (lf 774711505823563816) (lf 10537312397) (lf 10537312397)) (node (lf 2056371) (lf 9371702679952213475356) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 137998641856532) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 882786895388934164) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 8781532975879558823974) (lf 1409359877)) (node (lf 2751782921) (lf 112155286896675) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504451858498) (lf 9150404808059149271080) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835899561) (lf 114359611818040) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 3309929) (lf 1044949469739221062) (lf 42334217805837)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978771065159822) (lf 963870381587365942) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 1108013062084804712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 136351656640566) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 140746616168456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147509) (lf 1153052355618258952) (lf 8121147509) (lf 8121147509))) (node (node (lf 1581215) (lf 918841537910636588) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 1134992876326420508) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1130493676490096662) (lf 843877) (lf 843877)) (node (lf 1157564759124410560) (lf 7674584207470803320854) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1153052357631524902) (lf 13221601413)) (node (lf 128104447402149) (lf 1135019264605519939) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 7896161319033439420456) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501029) (lf 138001863196740) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 3375485) (lf 9003074071839315427408) (lf 918828891447050372)) (node (lf 385069) (lf 105564391079976) (lf 385069) (lf 385069)) (node (lf 8929188018558074372242) (lf 9150548936441364922432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 140754334695542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 774708756574732316) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 16912449608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 8560226075896518934540) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1351717) (lf 107214061240366) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9150359766565317345310) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515)) (node (lf 3375365) (lf 1153049058022850582) (lf 3375365) (lf 3375365)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1071971067906097208) (lf 9597689991)) (node (lf 11611234443) (lf 1117010363385823299) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 864785691287486508) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 114359611818054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 10603749406) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 117659287601196) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 9372062999808240975958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 7674593206973476683784) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10134659209) (lf 810737553727979550) (lf 10134659209) (lf 10134659209)) (node (lf 11511308769138242388008) (lf 139652339056726) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832803997) (lf 85221681184782) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 1098956382189060110) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526037914533249156) (lf 963869282075697204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588483047582) (lf 864777994706092062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 1044925280483213348) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1153055656032239652) (lf 1335429)) (node (lf 127005338427527) (lf 105557948629027) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 7822194198753371848744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118569510) (lf 1130533259983028262) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5033271307) (lf 3473761) (lf 8781587035567761784900) (lf 5033271307)) (node (lf 1062952877763674276) (lf 100066027552796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 819754093060210740) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 1098992668690514000) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182981059645083369476) (lf 1335368) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967255) (lf 1044920334828765192) (lf 8120967255) (lf 8120967255)) (node (lf 135805995245751) (lf 1153029265873731592) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 92363808899107) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 6715398554930970476572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 137998641971220) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 7674728321559367811092) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 1062940778772873254) (lf 2483134469)) (node (lf 57727112241161) (lf 117653516124195) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 918826688061177896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129425576) (lf 129752774836280) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797121271134789642) (lf 3482023) (lf 140751447654470) (lf 9887797121271134789642)) (node (lf 131403384971431) (lf 10603790366) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 9150548930943806783542) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 1071986464089030764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 112163071557696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 666609718919331852) (lf 2056413) (lf 2056413)) (node (lf 8121147449) (lf 6051207673089068548108) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843357) (lf 1008900885470511148) (lf 1843357) (lf 1843357)) (node (lf 12685058221) (lf 6420223629252828135454) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 137998776074262) (lf 942183) (lf 942183)) (node (lf 1157563659344150720) (lf 747680006213517334) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 936856480001851448) (lf 7231862348606289805445)) (node (lf 127554691580068) (lf 963886874261880899) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729259970569) (lf 9371909852132142661672) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 1130531062973005892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 3506557) (lf 9076861061328427384936) (lf 1171471)) (node (lf 4362444841) (lf 117659019165736) (lf 4362444841) (lf 4362444841)) (node (lf 5704818709) (lf 954875276826345544) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 666607515399782408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224791) (lf 819744752848519196) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 123158993305676) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 1098963530625744908) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 1153051256375050252) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 963865983540813870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 7527055295275178770462) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 1153055655092715542) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 140753058463800) (lf 11208351879)) (node (lf 15771984011) (lf 1117015863829921888) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 954857684640268332) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 129752774836294) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 139649520484396) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151127) (lf 1130480481410842632) (lf 5839151127) (lf 5839151127)) (node (lf 69827109511255) (lf 9002758780282980319240) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 237595) (lf 86866250981406) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 138555109113976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 9076861011850404134926) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 56628003282983) (lf 1135006073083625524) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248559295) (lf 9371810767442782191646) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 1130537657895387172) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 882795691616272420) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 1107975676206039076) (lf 548869)) (node (lf 88859811120685952419553314) (lf 107214598111286) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 9371900839435329765406) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 91269867438118) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989884648439812) (lf 3211609) (lf 140753461166136) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 1135043456478969976) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 7896161321232462676012) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 138005084799046) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 1130493675550572552) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672243) (lf 936823494652919816) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1269907) (lf 954852741804097566) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 6420178592157042720796) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 698140415546802196) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 6125057704176870785044) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1062940778772758566) (lf 1597575)) (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 6715398561528040243240) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3195235) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 14966988943) (lf 963869282075738164) (lf 14966988943) (lf 14966988943)) (node (lf 7986913395) (lf 140754334384208) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319459988) (lf 139650057355316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967241) (lf 1130534357481406472) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968363734) (lf 140746615734280) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664369572064459407374) (lf 963877533915988008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 9297969746852769595420) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 1071941933398343700) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969537) (lf 1153049057888632852) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 78582687194285503361908741) (lf 3277113) (lf 9076734924254977064998) (lf 78582687194285503361908741)) (node (lf 57728185999397) (lf 138551552344136) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436416071) (lf 1134999473396187176) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 138005084799032) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3277175) (lf 140753326932038) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 136350046027806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097868) (lf 963875879145504832) (lf 15034097868) (lf 15034097868)) (node (lf 112434676557187077582258228) (lf 1108015258960576620) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 47830836371463) (lf 16912769148) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 138551351017536) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 85221546852364) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 747674508655378444) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 319523) (lf 1144008871808360492) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 7895963155152276619294) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 936833944711200790) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 129749620408376) (lf 4764803079)) (node (lf 1400875) (lf 1135023665269669972) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 810742495758942252) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1098986071620747332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997189164187654) (lf 3441023) (lf 9076897092324469669996) (lf 1215997189164187654)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1135043453861691464) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 6125057697579801018376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 954852741669879836) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 738668406630473742) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 810734799177547806) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130511269615927332) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 8781397866791225835556) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 9002947946860493013028) (lf 155659)) (node (lf 96218610196615) (lf 963870381587324982) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 91269867552806) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989886728839172) (lf 3359067) (lf 1044942872669372484) (lf 1188989886728839172)) (node (lf 7315234829) (lf 1144052854756982908) (lf 7315234829) (lf 7315234829)) (node (lf 121510062301381) (lf 7822230230848925761582) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 17180876870) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 136351119769646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342678) (lf 137997836550152) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204444672215) (lf 1098953083654176776) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020038606868) (lf 1116979577060089886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 756690504137375772) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 747682760227078164) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 747678905762365460) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 140748628885542) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1135012667535679552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276495052932) (lf 819747495990444072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 138001863180344) (lf 8121032745) (lf 8121032745))) (node (node (lf 24740957888523) (lf 3178857) (lf 1153052359644790852) (lf 24740957888523)) (node (lf 7449468967) (lf 139648446742556) (lf 7449468967) (lf 7449468967)) (node (lf 130856783577290) (lf 9150539922645040398388) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 14227767363) (lf 12147925125) (lf 12147925125)) (node (lf 34638441930791) (lf 116560447045686) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248285167688) (lf 1130538755527983112) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957162926262) (lf 1153049057083326472) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12819095695) (lf 819749701120606252) (lf 12819095695) (lf 12819095695)) (node (lf 4094009373) (lf 918820090991411228) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 140747891441684) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 738672806019235862) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 1153051258119880742) (lf 13221568645)) (node (lf 7046766601) (lf 963882476215304259) (lf 7046766601) (lf 7046766601)) (node (lf 4899528713) (lf 8265060171711282511912) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 17181139000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 3449251) (lf 8707908152260916215888) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 95668786282536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1144019866924679232) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 1130538762373087342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161190) (lf 14362001480) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 137998105100300) (lf 2056395) (lf 2056395)) (node (lf 141303956283625) (lf 140746884055052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368227) (lf 819750794189783086) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1130533258909286422) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 140747555258390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 17180442680) (lf 2617434119)) (node (lf 7181033515) (lf 1144030866671910996) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 9297969755648862617644) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598572) (lf 140750642962500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 11543314476) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 9298122900026426048596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 747672308692598792) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782145159) (lf 756694358199435294) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511308769138242404404) (lf 123159664394326) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16980386013) (lf 85221681070094) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 9002749776382260445198) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 107214463893556) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9150395795362336374814) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130531060825522212) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 882795691481956388) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 9076861023945032040484) (lf 1106053)) (node (lf 127004935774343) (lf 1135007172595253302) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412128261) (lf 6715389554328785485864) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 1044926383417786406) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3318163) (lf 140750642266180) (lf 1138699)) (node (lf 130304812884133) (lf 94568469331996) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 9371765740242601426990) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 1062963871671484496) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167561) (lf 137997836664840) (lf 5839167561) (lf 5839167561)) (node (lf 136905775308983) (lf 7674728314962298044424) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386137229) (lf 878296496611885096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 774704902646890524) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 882790749048438804) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106302) (lf 1107966880112902164) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1153029267886997542) (lf 2483101701)) (node (lf 7046766631) (lf 112155286896707) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 9297978760649094119464) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136355080093924) (lf 138002668585016) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652997285959254020) (lf 3342697) (lf 1062963868517138502) (lf 9887652997285959254020)) (node (lf 61026049810447) (lf 98966650126366) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783577230) (lf 1116992771199664182) (lf 130856783577230) (lf 130856783577230)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 140754333794312) (lf 1827037) (lf 1827037)) (node (lf 66528440393785) (lf 1153055654153191432) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1843359) (lf 954857689941966892) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 9150503880653881835548) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 747682760361295894) (lf 942181) (lf 942181)) (node (lf 9482770506747171569856) (lf 8560027923010472411158) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 9076897053841562697766) (lf 11074183301)) (node (lf 128104447402121) (lf 1144026466477916236) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 9298113868637915480104) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501005) (lf 936856485035114564) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828892453707914) (lf 3391869) (lf 9076861048134287851600) (lf 918828892453707914)) (node (lf 4362461225) (lf 11274879016) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1152998479547695112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 783715955829489692) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 17046683720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1062934733606715404) (lf 6510321749) (lf 6510321749)) (node (lf 140754200477928) (lf 8707800028486463782924) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 9297933719155262193694) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1107970730551590934) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 9076861016248450646038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1098992666072973368) (lf 10134560903)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 7822284272944942678060) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 138002668585030) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222791) (lf 13087522846) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 123156845821996) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 9372081019704308629600) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 8560036922513145774088) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237129) (lf 819744752982736926) (lf 1237129) (lf 1237129)) (node (lf 516157) (lf 136354475212896) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 137998239318030) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719069) (lf 140747018272782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130534359360454692) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 1098968476816965668) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 882796790993584166) (lf 1597573)) (node (lf 6715398561535624495238) (lf 105564055601216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 7895981175048344272936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1071947981182058534) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3490145) (lf 9002947964452679057476) (lf 2885804043)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 7896026217641687826484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893033) (lf 1130537660848177232) (lf 893033) (lf 893033))) (node (node (lf 10537312403) (lf 589891) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574692) (lf 117659824472116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120885321) (lf 1130531058946473992) (lf 8120885321) (lf 8120885321)) (node (lf 140204310323415) (lf 936823494653034504) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551816850382935736334) (lf 92369916067880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 7527055294175667142684) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 1044920335634071572) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002361) (lf 1153029266679037972) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 1071947978161831974) (lf 4630618117)) (node (lf 3825541157) (lf 117658683621448) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453701) (lf 954855485617012776) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093864) (lf 138004547862584) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 1062977062656868422) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 9371909859828724056118) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 1130534364192292972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 116561118134336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 738675560435449868) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 1153003977374351372) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075613) (lf 1116987276527599660) (lf 15101075613) (lf 15101075613)) (node (lf 12685058205) (lf 6715371534432717832222) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 882790749182656534) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 9076545764274534137878) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1044942872669356088) (lf 1105927)) (node (lf 1044928033423917192) (lf 963886881576763476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047094345) (lf 9298167911833444024360) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 1062957274601717828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603750411) (lf 3539325) (lf 1153055660595642472) (lf 25840603750411)) (node (lf 368681) (lf 123156577386536) (lf 368681) (lf 368681)) (node (lf 7852433429) (lf 1117004865827602504) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 1153002877594271752) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708439) (lf 864780749122306076) (lf 14429708439) (lf 14429708439)) (node (lf 35737953558569) (lf 136353133035596) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 1130537656284774412) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 1153052355886694412) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 1008901984982138926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7822203200455068467230) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1130494776941264932) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 747687701855387684) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 1108015258624950328) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 1117015865977405536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 963864884029227052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182190) (lf 138004547862598) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 698136016694919176) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511223) (lf 9076545756577952743432) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 253979) (lf 107212987498526) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 139654620758136) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 1153051256509267982) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628540153895) (lf 1135006070465912884) (lf 56628540153895) (lf 56628540153895)) (node (lf 17248559293) (lf 1116979577060130846) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 1107975678689460260) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 7674728330355460833316) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c27f843aa4e32d4c937c74d202549b62808436a4d71f7c045526990a621da933c897106149962eb868ea4c7497c3185261a3fe497e8e888aea4bb0abc104525b8eea19bc92cc5d70ddd495e20185f109b6107a92ac7e910a621dc8ff4511880a10da287c50f0a821442929c4c90a19494635486050bc1493e0bc8f8aa49b137420f51078816441a925c051032a4842921c33b2485492691e8872a48f185c282843aa48b48cc03388b501160d5644b87e686a70d4c1c48354a38707148e15243838e490a416c82d0fef23143fb52438c2201bc1055241838e03fc199820b247f053c417923d9176201a193c1e902760c8e1938381064548ee0bf875f0b020f7c3c690fb034548e6096857509e145661f891588fff17ec31b46f98e221ffa379c46b096119de37c85c90de519ce33b85c70ce548de1c3837f0f421e6a91ac4b7095e02a407d52338c1e18c2272c4e50aa548c605080d0a45f1aa430286f0a37f0c1c8df522b87d20d32913c5df005d41de83b9227245548b62e285c70d1d48ae83b9070a453180424d8676a44f1d0c8685075a0e241d43489072916f214c45b41dd838a00f414881dca0ef1d1439f9076a44b1aa490a522382720c82910c0a101f51cbe35486f48e571cac2e8872ea3af0df48eb88d4a43f073c113c629044d48761f1915ea43723ac428c37d10be214290cc341242f239c420c8cf1081485631287930e51484e39487270696142a908c0a101a5483e0c4818301a5483626586b4917f234c45f520b83a209d401752098f261a3a903d1ff23c20232902c06723c9480e19a820aa403186c8ffc40508711b2e2028073087507862f981e10d9647f641188c1917623028fdc2ed073947e61c28397053547de0e786270bc147d610591f390ba1f7a8f8c58d096147be03a91b8a3db47b459286bd163947b635f86c116d547ae044881f903e47a646987e09073231441c51e790ba22ba8f2c4050872478e04491e190da23443ef51df84e60b128eece47060a36aa217c04f085d476e30f8638a3b3005440e88d10f7d475e4718848a3ab07148a581e0919b0e941fd47d78fae23323b5c55b0ed51076201841ca3a7101421a51d191a221b28e7c53f0aa2127a8e6c335185d472e0e281dc8edb1d743b6476b8eba1daa8e2c7652389472620185e908aa10728e3c7ef104147163558552a3870c142f5804103bd47062f484590c6146fe0e3806f066608248dec371237720a44688842a37309cc05380faa36f1bac3c151b582be16540d840db8b360fcc3cd40d781ae006406d51b38ec6164c3918798a35f1b9c36a85e08f0b0ec432e87708a671d8c1f3858f0f521e6431283bb0ade1e1432291a4890b163c8d74481890214cc24251b18ec215cc36e8786a35f1d8c3d491ad87ce1e6a8d5c17d09be063a8d4c5770f09469e23887670b2e1a043cd838b0c9d46963b087830f0a1aa42ff85e08f8b016421547c3802a1f143e151a38ec61c1c3cc85410d6946862d1878f233f238444c5143801a00048a1519d87e21e728cdc5fb085146662fe82550c75465e2f581dc8fff0fb43cb47cf8f9e1ffa8cac4e309ce154a8c9c18b232316740e142bb814e0aec07d518f85ea0e728c6c5710941462e176834e911345f442247cb8f9622242975175830645d23cec7630f39211e45d8846a313102c21751878816073402d802ea30b15c42a95141801600048a047fb91a61fea45cc8d11171360e1da81c291871f3c4614d819b0636042a95183a2fa22c28c0c60900b610b28bfc89710d1450608e91410a5d45f6469881e904f04141ce47d38fa6209a8bdc475098d02ae0c480aaa28714bc8a1841ea2f322cc8bbc8bb111132be1848caea2eb154c1c3819aa2e715b423584c5093d0c5618a86070d5a1bda8b2c1e5005d204e8b28812a2e319e416547dd90261f748b7c8990b4545b63b182270c4e18a43ce516b8c5208928b4c1cf044d459e07c82caa2cb238c44c5163824604c4017516181f2457e13982caa2bb15c4277515ba29a168a8acc7630b2e1a343cd515790ca1fbe46287ee8ffb22ec3fe51558d521bba8a0d1410ff5454e2b783c122a31d843c2514f91a6218a8a6c8d71135452e4348897104945262bb84a2a28f0edc89351458a5e450e431914191a6221a406c83d119e203289fc273223d1e5e3b18796a27b003400085e9083a18c489dc86311a622c289cc2db160944de35f83ad0edd44d613982c6a267188431b464184e619a40f3829c8c7f18fc2e28640a2631f6446e512f815a19448935115875e4452896c8e111a9448e1d59122a2570e44167512983a2074c1ce512784e60a82892c761078a19ac3c351098eba4422891c75d0ad21afc3b75121a2160fea41ac8571017236440547c18f8220d4138511f83c60ef414d483b90ae236441d511d881a103c2a9511b924224740175119884a00ba88bc1110d6e13c288ac5690cb21dc2889c2ed222309cc1de839ca21f05f42b4818ea21b0b84577510b91ae215a884c5690edd441e302842ea20b207442ec8d110511f6e3ed885c914b1f0445285c2a2071324278510183d2098246bc8d911ad43fe42a90fd91c6204a87dc8e91033228440c48e191c6238287cc3bd053943de47088e310a91f663ec880ea1eb2be405a8b5ea1e705f42ae83a5031d43c60bf858307a2068a877c471095d) (ReplayFast.packedGroup 6 0x46b28cdc40b233546663119198857701f415d410f830e043a35ac7650d6909fe0e8827e8f2b1d8c3ca47998ec61e623cdc7630f35088e0e782228443073c110419b8306066a0fbc1cd03ed07d60e681f483e307340f841f3839a07ca10fc1cf043d10ae205842a8863102c218464f8ece193a3c1c7610f051e063b087808eff1d843bf42f983a60be226ac40f09a906c60c281b08f0f1d843c3510987664422216c40b085910a62058428a2d701fc8b552418b2e49028d9c3ed2365036e3b180daa303102c8c051258aee4492931c493085944ee1c8838b069d10d6307840524c610d2801c4c90a113ed60aa802e8873116489d42a58f761b743dc4225887205dc112420b8c22071c975820a844b3ed4112807120050a7e14f838305494b7e03c8094a5530264073528f80864932889c6450cd943be300928ea01f0fa4889480f901e0df4450884e9067214c4194fff84764aa2112c43902f208927f9c46b09413e2e31292de90db19148774225a00608947f98745089a3e2c307840508724bbc7da8501087621b446888850a5e135c26f84dd201e3ffc217c605081610ba977c17708714bb631286450bc144ee02191c122764932975d1e70c6145ae0e7834b22d54ba63e1886ea5cf11ac257524d880617a492652e5833a070a95cc4052571042e8e2855302161352274c1070aa5139627484e4a5c7138420fc403083d4b860e3820aa553071c30892a8a5bf1e4c393422780fe073c1a58226a50317fc94052dd8c1e47fa96dc5e70e7e48ca94dc03501154a2e078802ea4df4af43ef5261849e023292ec1c724b94686308900c887310e48014eeb8c1e498221cceeb00ce0894228860f080a468421c524f8c8e154a45bc8b70fd14906346919ca3430894228824f20274a6c4364829905223443ef8084a02301bc920500b8ae213c27f1c16506a51f9e91c81c28c3308e403286190e6e1f9a465c581234108969459003201608942278eeb1fe6232c311924f1fc5232e11284411ffe402c2278eeb1fe61ccc96b8fe300e6186c119926f202213fc19a92031066214c46587050d4e404a937d26f20154b662358552a5af17ec25bc2570c7512ce2598543096d4b5611c92d3866a46f490152bd81ce1fce46887f2a47f0cec282923f24d94a2e80182251fe64a2c7f1844f1dd6493e95e82330c3601cc2809241249d4a2e112900b089e1104775928b1ffd2126471884906f94b4631a85e0886f071c156808d23e60812112c43704494b3e07f92cd89ba010c08e500d838e08d480652cb8b1a16ca961c6a90e4d4aee11a808aa56f4b1c9504437a00610dc03c807700be3f8c30d8ff31f6a1014961488b8a02222a948c5f7011d23263f4885310ee144221bceeb2006017c21b807f1fc605cc7f982391f1600d4951488b880a222a21bcfb51fe6017c8018eeb0a02092c2028436911708e430d92b7110d10de04684370fd1221e199926c90c7100c431480180de186492047e7a4061a9c3829291106513de38b8352844b1f9c775900b100205dc11244f389e614e427b486389ba010c29788871116234c44b88631192107c2db8704a56701cc9594807876e0a6a112cfb5200608947f18ff30666186c03884050a0210ec43988bb100e053c07f924e844b188c12b81cf044a3ed48018501169e1c5c2874801a0161f9c4008eeaa56f499c21d4801a00620042f192bb256d4b268ff92c781ce1fdc43852b79fe618f431192b71fc54aee95d92bc9003200495e52c58a92150c28452b784664ada400cff32006101403888011fc6186c961c3330a0210ec43a8897106208cc93652c1a4560fa495fc3910589200680192bb00e210140e78623251608947ff832910014aee0388ff3080a08a412b8fe3038e186c19992bb041520062808801249d4af60bb8fb4a56f4adc62290110e86188480785f90c794aee419885310ee4ae6280843aa56f1cf4622528b8c46095c94548018086137407f841f029e21844688800a56b16ec2da92a98666082a947c40b255116e62dc85b70b6a1414923833710ea4a3c38252b3a4e6499c90152b188d612d2901c1c724054abe07f814ea55b174c2ea802ea557101419d924724da499e9338874a553015424d842ca54f12642468552a54b16442a952a3a3c64802950c61323fd49a60ca805101a510de9348436a53f188c31c529d90524a6e46887df01194a6603391fea52f1c1c2f0529580ce49ca949c6ad07390d261a2834907394a1e2da92048fcf4a1c3f3529190a6232a453c8d3114e170a947c8971191230e0e7822490d3230c434528d8fc2021a945c5fb0c794a268f48086a50f092c7f9527580ce49d4043528580520362809d00f0e9e404a941c1c700ca480e30c9202811f1914338408d811a0004047525ba4b61dd4139911f0ced496692c866ca5031aa43ba86eea4ff202c40a527d84f60e728f4d1e910c549ee0cb813ca4e300e492b47e78fce402a936c1c70c36082a8fac1c7066647d404647e7a00649c43f38ff2a01b0ab410447e78e66019c202873d0e8602348099011201e1fa43f386210d52214c44b8877106249ec7f1900d069649b47da500d880a1cb490a84f9201a184c21d527b880a071c30d820b087649e619484f90e5949de033808d24eb1fa44298877240149c68018067011a1fa4429887724e649c48085273880a)) (q (ReplayFast.packedGroup 6 0x41fc47f9017009a244404a8079218a413411992f6922341fc7eb822904a60964826835321ba0ccc308891091ff00ec05681d5038a08fc1458305053e23fc8ec81d8a62718240f95311a57214043e5c7cb10e54ba607f80990076101497492b8a61f010c20180ff22da4b3a986c5910a114c2e0bc8fa8a5f71ff441152f9809e025297bc61b02ee05e483f8fd71ad63ea297ac611047a0822431c5010c2e0cdc43152f38c3601cc15792629f5f010c7d752db96e22ddc28a8b68a5af0b0c963c62722d146de16191b6a5830fac1a84f899f12474a95cc0712571492636785e090c71cf4431521387c210028e4c06d25420ac496351a185da0c728abc2f5241944de13d85e081d71a8c11240e981d6002407450078a8e15442584ff58b9e19b27f2c36516453ee62cc81b09f6f08cc4434fb38bda026401f828f0176455c20e4fb18c3e17dc31c4faf89ba106a7d6c46b09393e2e1f6839c9f1345dc4394f858ade1dfa7b7c84d10113db62b584ee9ed71aa43a48f8a9ed347449004f678c8a22827b2c03f23913d8e2f8841e9e834b84933843a8feb1fd40734f3d855a0822298c53101cd3ce6027882d8bf610b20a5c2ad105902760a5809d009205dc79c8f3d1eca3dac280807102f23d8c3e38f691ece0ccc30d92af249210ea79ecf390296027402481770f8e3d0426c8f3c9e833fc47d98fe106660ab459592c116093cf60368faf24263eb279cc14b02ee089479c84d91f6d3ce68d082249ad714048084d6786664ad2052c0a501a528f65958149169d052e112814b235520063fd880282970274024822502f244dc2fd9189029610b23e3c25725bd052e2b88225226e4bdc0bb92f50966494430f84f125ae4b6c97d844702963e247f08801200d16867f28ff5046e3f7a2cfc5b5083914c63fb87c6813b05e4112809d235605dc88a925109de14c40bc85a109b23ff47a0859f1f11168679e8fb11f0a167e23c84dd19b914c6235849e89b314045a7433189ba2d320a5c5010a06401a04ec1771f723ce4979804f0816089404e8f6d0bf6462497c842c813b3d946b38d6b009e3dac20280710a02183c51e843b10de21cc91e91770a62167c2d081791ec63da407f803b255e1d140a587c3066214bc04e81a509b2206c29a45318a6214ac39f84d71edd3ee60278fb90bf610b48c4840b25f305e4259861f096e4be27dcc04f02f23ee488a92510b1a1bcc984c42d085618142784fb9a5e605dc11284b31f7246827dbc6a31f6d3ee65a78b510a0201b47db92dd10e21fdc0368f3d013213fc0728fbb1f7248ec3c98b56a60f02643e153058c023fca981c4eb220d4c0630f863aa5ff05e427852f3a5e64bfc31192d6a5b7111c96d52ffa5e6013c2fd842d2312102c0bc92f8a5fb166c0d852fb8c3e17ec3a58636918f03fc46352f98ae212cc928846b0de6187c27884a10b2e191431b868f0da21b742f0866f03a20a6c1bf82c4a5ef111c7f852f5888e3eca979d137044911be23780aa9bd737a46f585529223071c48892e10f9a20c2978c47908394bbe2fb863aa5b73f841198ff0a5ab01ac156861104114ad690092aba4ce49b28e4c47923914a3e3ac86a90ead4a060369244a4c747d4900525b8c0210b2928c5410a9212c2923c3e9069d4916900861b055a47d27b7d1890c0a3dba91fc3290e6120b6073882d0411484e900861b055a08cc8fac877106608227f2c24d04663f928dbc627044546ae22984471ff9445629b9114a3431a8c80251978b1a1bca8b6c7fd002944de22f84472009445629d84b0a01b17fc92d48e38aba46aa085d11d021523663149212886f08d421b48d388a24912468c23923e907860e281e0919f019496a48c780e648fa2dcc0710b71222e039888a918b073c8b648bd8816498a45dc44d25b522b603091a08c330cd430c48ab80ca4032454c06f256922862059250913f01cc9554897880a491a443c073110d22560e291968f0b1d743c248938ec246da299c5330909063e0be818e833f05fc0cf41a582fe06923b9c75d0ee5076e0e281da83b307140ec41df838a077a0c8c17d0321064e0be8192831b05f40c644198806106220dc403083510862018420834f05fc0d341a382fe068a0d0c17f034108160e382048877101421d4209838e0822103c1c7040d1e463af87908f1b1d7c3c6478b8ebe1e2a448c75d2229223e3ae91368edf1d743b7443d880a10f23b8c75d0ee11e3e3af878e91071164947485f8e924a0240dc85f1035204642f88109097228442548819142227a429c8a111051f4642987d08fe3214c3f847e990a61fa23e6c8970f9921d644b887490ff22f4440461d919e1872080c8cf020120f6467883c906f236441b47c991b21f2243dc8d910fd2136471884c90f322ec46347f9918a1fe2138c8d304e11fb646987ec8f7f23443df461d915a18722e1c8ab0b85213e45485c28a6b225429a484d911e14d2425c8930a6920de448853488d321ec23447f990f211a21bec84f06f91f56426837c8f93212c1be4271906e09c2080c7f90201011e3ea8046802b1f2400a47c78f8e00523dfc7bf00291f363e680148fa31f4400a52eb8bae19ba950c06d254149b6039926ca52b113c94a520d8eca48320eec5ef03b948060399200a46f163c91b51b5830a46d28d4c7612351470e12391c28f8b102c3e251ad8ec6) (q (ReplayFast.packedGroup 6 0x438c05c8101209a3f5c99e8d6720fd0ae687180b902024134862807b1fae005c99e85fd03ea0bec83f8887066620bc42383710e66476a080c07d236d03a63088745238102e683f80b901fa3cc47be806101d241340808fd7066610da080c17325c502e605c9319215502e605c80e9209a03f4798823920fd02e605c8f5b0572437493790d7262a040215cc0fd1e621194080d36901d2413407e8f311efa1f7c42e8101115a4372080c7df23a202e47ad80e9209a49bc86b931526d502e6971805901d241347be80fd1e6202e486e823d0c224c0c87385e708ca1cfc9b188b70c6102e697180fd1e62431422780e9209a186c20285fb21c6187c7be80990066016408881c700c23b0c763842d08ea18ec11493630fc21f7c3f687c310ba474405d80b9041249b495c843b075e0acc15c82eb09f604043ea5375806a116c7ff537380a607ca9b5d20121894c5e18281d8a5c73ea407e8f3120fe03a48268239006a3df403080850fbe217479e861b218949ee3049316a1d709042f9830b010a207c0ef40e981d243747be90e30c4e41fc8759199202d493612a81f48d5b1ab417c50eb81fa3cc4125803700c202143f0917d26b2439c9b090ea81d33df49b580e89333014493d40e9a6e603f4798824f133203a401a924d0c1e4312926d37301fa3cc490290c481d302b407e8f31049e02343ef87f30fc245f43158fa9032a41fc3a286a321d6435c2d88a9515be2b842ae8755031a4dbc4059017113600dc44a85a305aa160c0744999a6e603f4798824f011a0d5445a87e122fa01847ad809926ce405c4cc8fa926de439c45d90c4933303f4798824f26e602343f0917d1eb64d9c80b8033229e438c31392e3133249341bf838b05820a84111801703e549369b980fd1e623d6c01992e321c6189c92690ab00b607cc1de93230542088c110839100fe0d42926d373249926668a780fd1e6200cc97187ed03e207d4140805b016e42ac20185e9083e046c08a89990f854b8e2f186090c0e4b8c855537381fa3cc422890c4a6e30d54042536f80ae181c18d81f4a6d74dac862536d80aa10aa9b5c0fd1e6211443078f7d00c24954114936981fa023479853678bd64cca218c60900b610c2326c28b159909fe326827ea68b03f47988445268a18ea2e3c5d70b8e1bd29b1c03300c2022298bc05b23114bee97d81dea57b11d420e50e3a1c64c5a937c5fb1179438e07e8f31218a113c87190c5267a49bc979904ca4df4d8c85590e3218a184c07e8f3124de4cf47648ec500fa4af480b803724094af602d92bca6cb016498148bd80aa22f29b1d0e3218a184c07e8f31267a4d7e01c9204a62b03f42308f30a57b095498a525d8c2a4972937cf7d20fe03f4798933d21c649bc7ad935f0062000c01b8039202e42ac2fe92bd0fbe023423088bd21ad4af607e8f310562018495e535f81fa3cc48718061267a4d7c3f087df22fa21749b1904d0c464664875901726c24d6487353638c2a22aa9acc30726b14d862fc874f0c6d49be07e8f3121c60ac4030933d00660264937935f81fa0214798535d88ea4d6e2fa841ca6b317cc0ef53578c264d5622291fea5e317d497853538c264d460199204a69f04cc190446d88da193a9a6c2ed06a14d2e4448370a5f74bec08e534989ba4c729a3cf690fbd4d162fd90aaa68702248f98208a68321d48ff52e3a5c6439a99fc07f26294cee99d91fea67b41fc07e824b1e614cee8f08086a6731efc3f580baa3770c1419992e123760db299bc06b26554cd67b4904ca66700f414591caa663010c18281dea65f211c1ba532d89f210f2970c06f06664b82995c09902954ca630381f4a307011422181df230648ca993c2ed07d20d42992c5370a194c8e1de9126a64304cc881531f82b2043a98dc5fd03e5479e11b8f3d23ce4702952c4c92549497e02285f51ffe0c1443587d303bd47d6039861b24b93ffe26e841e81fb05dc07e48ff91120dd207ed0c51fae03f47be806911fe3d6c024850123ea413403c87c7012a437411482530c1e113483f901708761d142f58ffea3eb14040348049055a186c8fa90dd24be140421d930b0882435c85585fb117947d630d844d046e47d421d40fd91fe3d6c024807501fa025292fc87710663edc83f4fffa4be48ca07ec8ff1eb641fc03a8049045202847eb8fff0e661d143a190dd21ce095c2fc904d00de0ccc98f882f247a03f431b530b8a02111c21d40fd8ba6175407e802ea5ef187c31b4fff80923f5c7ff822925ee2114421917d10ba4c6c98590dd04ae413498fd26d21894c2e9859016a63701d41948333209a1f1c96b9317a62e437297bd01704524bdc194931b0666437412b904ca63701d4315825d25ae4c5a985d1c326154bde1b8830526153ffe11480a100ea094c12c907f209a437403786111ffe0ccc3a2882f10ba48f445791c12156461c07ec0fd029e140486248ff9fae23fc7be931b25ee4c6c11480ad202e0a7c01e828b15de4c64855907f009e05e480b8fa901fe0c1457481d90646208c30287fd2312135c08e52f78452094c82692f721894c762fa91cb2296107a98dc075015a0254027804d2156405c14f828b2632306411f907ea633110486253178d32438a98ac6230bfa230c11181f5201e07ca8ecc60903e923fe47f930a92230e2c15048ff80763f5c07f809900d2) (ReplayFast.packedGroup 6 0x6249a0802f1aae07346f8828b11f94d061c283970542270c70d8d570aa214fc20584a31cbe39f401f861b00e64d046f8828b0bea08ac4da91cb08f2207474b885d1e7a12a46bf53419c3639f430d840b1cbe00fc2e581f304524d0475482591a42111490253418452386c73e80730c36102c72f8443268201cc30d8189030a20c496a82091afe0a9c07d542b8c56098a4e1c1870312073c017840b0b96270c6ab8e5f1cfa00fca158df103e608a412982551a423aa422e942d8c1e4812a15c5cb0c4e0a2ca138ea9285208a431d54298816397c2fa828b007e39f44cb82571a421114a1554279cfa102c72f84431361270e29f85510816128ca14828d136a50b4a13853f0aa2102c251828d136a50b431383850cae270c6b1542d851a102c31383850a7e11f434f8e5b0cae39bc4e1c9c326c21e1aa15c06709f550a62e5840b28520a3c4da847d1bca07cc12a869f1cb550a669f81f304aa509e34f8d529357061c0c489ab135200baa12c28d1a7d224e2b983c111251f2e27f87cb24e5508e05a8190a8430834131541f8a42148c5a9541d881e142aa0dc6010bfe13b2a0cc55b22421dc2a0bc7670c97192c2a9541582ce05ac01754138b021d7c0be855d106d504618d93fca81f1b5c37485e0a81b17442e286f4a1bb0f6486e540b8c0a4d948c494098196066a2a1c5490a86143291dc6fb027e48ea5fec5810b062ff2a03c3e507e61eeaa02c46b0945115622b84551e5d500e8518f1d08c642a29d1c75d274550061e38782a78f15ec9e353ff82560c8a9fec60703ed4fee107825aa7f3084c12d53f78d1a0b229fac3f1059b1c3c2c9879885930b341c582c8a7e716440ac850ca7e31c3c92053ef841a0d4a9d1d3a30ee14f7639193dca7db4fb4654836119394fb61b38359196d4fae09684eea7d344ec16353e78b1e1e949f2c3f10f354f5e2b793d6a7c718a411053e189a2043a9efc67d27b54f760b28350a7b70f7c2c4878ea7b311cc055537982224de29ebc7af22a149962e89264a7ab15943b853d38ebe1bfc174921b0f194f4635784d4a79f1d8c95253cd8d6212329e5c0dd22e14f26174835d061943762c090dca78f0f1c8a847858aca1e121bdc37b05060c329e2c67721154f0e3d593c18dbe1e0a9dfc5ff011d4ef632887868f9b086491545c38f9a170a9c3c585270d4eee1e9878ca77319142ff866ca76f237c8f253b5875a1b143b7538d8ade0f142c787a107da45443cc879b0cc24e329d9c27307e20b2a9d8c10106a54ebe0f1831ca75b19f43c753ab83c6096a9d4c2ed06414e9e36e939aa74b18048c453a3909623729d0c58921c54e7e278939d8a9212829cdc3c50f564e662b7878290a7214c23f5217a42e1e329cbc13309e14e560fc833ea727210440b53918c0a10b29c7c6270441476e37f878d23b61d1a9c6c62523494e2e470878ea713133408753878dfa1e329c2c29b0c0607d29c1c12b06414e063ba829ca6ff078c18f537d8992142a9bdc6ff05d207ec3c69217067d4de635b8320a6ef01f4017536b82c6143a9b4c3df0f1a4d1687d81a4a67b075414d5335815a1944150531991ca235c447531587220a72981c4c909d94b8e1c5829ca5af02b40c9526b8ac21af43b751e58d7a44228f0d12d0edd476e3eb88e6a36f212c474514587c60b2a873c7030f19438e1ec90dd8dfe1e3286bc301109143161748848a1570ea42af80b520ff046c0c9485390a62372826c4f109da405e02c925a9faf17fc37885d70cd93ef609f86fb06a13ea610682c49dc717f40f84ee19f523b8c03980711dc13b8e7d48ef300de3b8a7d4c06300ca019c7de4f7d80ca113c30d808b23c210ea7b1c5f526653d6e11f80b89e6313740219145083d3b262fe8ec5809a07ca256c23f266512662fd863a88634d64183934a833317e4761410380c2021207ec81f011902e602293592296495a01ac4310172438c07e8f311d923b1425684ab020600c401b8039006a405c8558fa90bfa13948c441038206438c05c90c501fa3cc425490d70896126499e80888207438c05c90c501fa3cc425490d7089612ac25684990862040c99e8ec91d8a1f843ef914f22fa474490091ff209a16d40e7807d04aa405c83f9333006e4d648e581df1eb6439c140830501423ea402893032156107423a80d9033244742a98107005d3b1e30d820889f747ac999449981fa1264798443181fa3cc4218849980ce4312218c4312189123608282f8886303f47988ec7006200e485580351f5200cc7ad84fb202e040c05c90e301fa3b24762826300fa028420581cd005e041c09184310932123425685529d8f03f479890dd08a2183c92a8ec69e8301f496b4ec7a67a03f40458f3089f703f479890dd218a11443078067006e3b1a21bc03723d64d9a081c43701fa3cc40819017006e438c05c8101209a019499e926b09f64312763d33d23c93b0e30f874f0c711f562c7879889f71f5421bc0fd1e62431422890dd21c6187c9a24103a1c603f47988103218a114486e861f0bfa18ea081d0c501fa3cc40818fa9006a438c05c8101209a019499e92a2857313847b14103a1c60ae407e8f31017204048268065267a10dc08187d50fbe13ec04548ad89f20ca47a047d5a1c602e4080933489f700e401990ab1eb602848c342b9817201ec86280fd1e620ae486e8451086f)))) (q (q (ReplayFast.packedGroup 6 0x13c026804b26821a7c6a984990c3e4d846b144999a7634fc6a583850a7e0e4c2a68d5d064a13d4a1e42e585ca353417289591b5e113c018806701121f848a7917d0bda34fc2f784988bdb061c0c4918700ae352c69d85ed26e936be1258d4689334d048e58d3e85cb270c4ac82e5093236bc720869f095235ea720c06700621a7c7208e5b00b637b412081dd1c9f4dc44124e41888a39026d7c0311cf2093c6d787e10952040c6ba4daf8bca15440c385470a7e15340c4914f22fa07746f591871ca611f422e841c9843118c73c40fd81fa4d9a24cc2e50d421a7c74942e592b200c417285ef04824ccc4128355093236a412085ef266620941aa88210fde0a3c0188085001202ec23d8e7489330b9412085ef266620941aa89c312b200c424c84fb26c6019c2548d748933126412085ef266620941aa8031184236a603380849b4f12a46b94c21870a0a3c1cb82a11d0a07541c2853f0726153422d8e5300b20c946cd84f10616137c6354499848217bc999882506aa20843f7828f00621264a134839889e118473a4499870a0e5c150849900b20a3c3f1c4752336187c1c287ff26c21b948d888391c9e0c146d7449988fa187c9b08e6e85cb0a3c4ac8031070a0e5c1508551030e14fc2a6818905ca126411487e3230e015c2fe81e9094630846d3847d1c5a382c03280850fbe21749018e6b0d521d2c27786f49b4f060c5cc8c690a7e1534a128d9708b631ea610c53f0aa2128c1c281830a9a1e1c27a8c2118d22e646428c8318471b1408d8da8984311f47168e671b2e0c2441cc65718dd1f8e041825a89330b94147808313860e141cb82a10fc650c424c85f91d86380a24cc61f0aa20e1429f87871846195c60d849909451f8e4e18959070a0e5c1508551030e14fc0c4918700ae17f477184a30fc60a3c7038e2d046a50a23f1c28f070a0e4c12587e285cb0a3c4e18959070a0e5c1508551030e14fc1c981891f66092ca1f82e5230e015c2fe8ee309461f8e1908c1b1d8611f473742e58c3e088c15388c30202092c1478385072635a46d38e0301321f8c0cc943b10720c7c61082e506ce3052a1fcfb31386187c14789590062007c29f854d04aa510c6b49441013250fc3f087ed017611d423e8de500b217ec3ff919b23ee1b44278544389521a8411254419f66270c30f828f12b200c46b48099287e1f843f680bb08fa37943ff943b0d0a45a2a1fc24b0062040aa1dc73304960a3c01883291b4e1f843f287ed108e02ec23e8de500b2362c1b883091c061d3c6fc4fb3a3323782720c47d1f65270e4e1943b04961a54720543b92b2270c34a943aa87b13841858c6aa87750f411f8e40938725644e1943b0d2a34940278e62a8770e141cb82a10aa214fc20884a328761a54a1ecd25009a37d2a1dc28d0d2a356c692847d0126306a4ecc9d900b6013c68249d99a2201346f249c392b200c44e189d90bde1a546ad8e8100ce113c27d49c3872e0e344e182c7070a0a842a881870a7e06248c384a30312061c8c386951ab6398c147847d1836095434f8eac93b31a546fa49c392b20e141cb82a113b21a544e14da7806215442a3853f0a9a02140338dea93874d042a8853f1ab637d46d3943b1a4a013c2518e6308fa306c121822b138550ee6d38241159950a623e8c1a9b4f17bc6ad803104520774412835522fe369c0278d25045202140338e80a84f02ec00480849b4f356c0188e6308fa10746d380931a49369e2228e8093b325641c28397054215440c381830a7e15340c49187009a015c25186951cc6356c6928da708fa0a3c5cc89d903d231a4a12c11b09de320a4eccc1b046a093c4e1ce1f1d5a188c11149b5916e02324acc385072e0a840c38189138626d40e69187286e00bca138959051e50924acc53f0aa2128c1cb8183071a355c75e9429058e386c15789d9016a2562a14c2550d323aa2a13c385072e0a844da8189030e0734480802e936b270c1c283970542061c1c68189287626d416381cf005e4d0448049b5a682061c0c489ab287a26d475e8df1055e386c0e7802f0ba6509c1118ea9045250a24dac9b508fa061c0c49441005e1734216943ea883102ca1fc6951cc550f66ab94258d2a356a9a0d341284a355aa1dc9c3070a0e5c1508551030e0e3429f81890946102c01781cf058e49146c089ab268251046ab534185160a3c6f84d819b020ac41568e1e9b0315442a3853f0a9a35b41578d80a48b06240c280fa93870e141cb82a10aa2061c1c6853f0312270c9a0943b058a50f4a1f9187286e128ca218d431a72352c6a6806b248a110c2228d5304b233eaa21c28f288626aaa1fc38d070a0e5c15089c328760b149a08551030e14fc0c49441051e50fc4d5802f0816128ca21c9b508fa382c1568d72a883350c69c8d3f055a0a344d5543f870a0e5c1509341051e23f2a1ec9c3287a0a3c16c89aaa86f061c0c49436a87b08a4a1e543ba6820e141cb82a10aa214fc25484a1287550f66a1822b046e34fc98d8d52a87712a40c3818928760a3c4da9433081600bc2e6842ca87712a43508d50a87347cc044543783e607342e5802ea86b0f441fd49b5830e06244d989b5005d50cea19847b08ee352aa19cd5108fa395aa18d4310456090468454319bba08d4682542fa85e090c11b8ddca85f37b41158e16a6830e141cb82a1030e) (q (ReplayFast.packedGroup 6 0x4c0411489b119f63414688828b1ec600f46d749b1816e217c70189b0944700dc0198d3e936302dc32285f70cde308c0e7861f070a14fc1c9854d0c6e26c43c1874d0d6a24842f049b18cde0e141c687750d9e10042f089b105c2288a0f8c61f04aa07c2611c61f070a151c1c6853f184618dc3cf87830e961e62930c2411ec5183605b836f10be00246a98d1d1cb600cc523860d1bda17d4930936709f549862228e788c1b3474930860d26cf019c73c460d8c06023c23a8a4710be396c04487e1229e10742da92051cf116fe02b941083e307341c28393286e07c400f8057281e0c821b7c009072e0e1414d836f0c1a354c52392610312061c8c38e5b080600cc9b38e7900ce16fc04482a70fbe12a43f992a91af54d9e75a8e7923c7019c8f19294948f092c71c45bf8066019c04487df0fe647443f084a91af648142889201013203942df8e170f86089c0a18dc88c1b187c05b8645070a0e5c14d92610a8e0e343069367148e1e64a144a478a9a187c0c48187070a0e5c14d9187016e180c0e686450a7e0e4c3a784ed0d6a17845239429a332308a523c01f0e9e187c05b8385072e0a6c301879f148d4d9e30f86030c6d308e1cb838d0d1e12a4162460d8c3e02dc1c283970536180c31b861f016e0e141cb829b0c0649840c48187230e073429f854d0e9a1d2c27687830c1a00bc523ca47223e18ea523c187030604f451d8a4713de308c4b1460d8c3e079431d436f801202dc3228385072e0a6c30192610312061c8c381cd19f6344468e861f1a2a0dbc01785e100ae0794680863909ba1ccc3068d0900e64d9c68a87cb1a5918363998d15118604043858cff1a5a01b43e5436f9a2a187c0c48187230e180c00f860d1a120954461924d0c72040417d873319fe01b41b793678e9a34ca1b7cd0d065234542a3854d1a5a142427f9273134e21cc171884706dd183668a861f0c06151c2a6860d0c724d9c696850909fe269ca12c2331a194d9e688853f0a9a1d2c68684ed1a5208cc964c4db1349183630d82291a1a4acc696860d1a6549860c48187230e380c68a84411a21380e22d844f1ca5002605b8397030e0e140c480091c06498495691870536217a956d2ad08ba114472952ad9a2a110c68852618012498422f8d18a4c3002423191c988a239d2701c00908ca380a8cdc6991d0144666a5885f8c02217a7b5c6a31aa139162eb86749c5315442a384ae9c071a646924da7813247224dac24d1a19183632286250f2612a43478cff054e026403692c881fb090c9b34009816e0e5c0c38385031218340048cfb1a2218048c3829b1a0a090c9b3869922fa3494458864501fa1cfc6948d330eea19ba07ec189030e461c68282430bd648cc68a4009849e03f40048d4b136a1a643518e631cae39bc6d387df23a2394c307929511764dc47358e6709f23daa6d3d3631b4d26d612789b48013093c05b8397030e0e140c49187053600244da8189030e461c69f85eb24663532004c601001206240c391870c021a643518df5044a217e248808e801300cc127828b26ce10dc34c88210012019c3f780bb08ea19c43228e8081fb02dc1cb8187070a06243a2873f0e7238b48c3829b10be03f4722485f849e35846ff843700ce3a2207ec189030e461c205824f01fa217c6b18e03086e1a640328e2881fb06240c39187049e44646b180fd1c0544663ba86010816061c0c4866f0ce6176c88c460d816e18343a28d0d016e183493080390e721cfc2f487e1229e107c28c919b0c1e00e42f492aca33700e42f487e1229e107c26b87df23a2466c9b8c067087518369b8824f284a1f841aa914f116a18348e05425a4c24dc668685e9030e060c12693710c6210e445888b5229e45f41aa808d19f6340401f8f63083e495c68284d71a52015c18d813ca6e3093430793710fc2023468a5371a29e1836307860d0bd2345401c9271255b107c768c4d7233538a62ff86a910be3b4471492278c8a47da8cdce891d1a217c7424fb38a02290251fc187031228fc520802e9f5f18047204ec38c1a1ce431845dd830e06242ee92269c8312442164d5d80ce09140454bb18472022a4acc18703124ab23f1c5510a8e187c257449989fe3df2172c6dd09e102de4ac8385072e0a8405b82e51cbe1264690804d268239f42208aee893302dc1c28397054225641728e5f1aae1f8c6f880571cbe270c22d84989387092c71e449989321f848a78da31cbe060c29f854d09de3ebc26e8c7d016a2ec23f1c2411ec620941aa808d088a39f2172c03100b6013c02c93411be234846d1824105ca1266046844f1cf90b9612087e122fa4c5c71e40b792b20e141cb82a113860b943f1854d0a7e013c02584ef0aa2128c0268499051e02dc23e8c831aba4dc46cd4d5d83062e641c283931d8502de2a6853f009e012c277828f006227646cb80b728662bc205bc5ef038a0a3c72980b7095a38b205bc405103a20843f784a91ae6026403680b715e604543df47e3870a0e5c150895913860b9424c828f1aba11f44ec8d1100b23ecc23a853f0a9a466c3f184f09abb0b944e18959070a0e5c15084991c823454147803126e227646ae8daf90421fbc6d79375813202ea9b8c5510a7e104422084a318f53ece34f8d1c9d87046c18e8c689c831a8468c4daf895233fa6aec5ef0bdb12b4686449999f6) (ReplayFast.packedGroup 6 0xa2c5734115860e3052004c13b022a346473a80670b7635440048a350aa2151c25784b10b3e49d470981010b7e08a422b82248b3f04ec08a88391a31045605b8009027628d42a88397030e0e142a38189022a11d42cf85bb095e12c4948829b230e380c2df860d08f2394c40fd2751c1518366a692751a8516ee0c381891446461c0f0459f822a11d4004813b146a02dc2a88397030e0e142a3818919f611e46889187053616ea08ac0b7001204ec51a85f70aa2061c2a3853f0312045467d8d150b3e34148c3849f1a2200fc21f8e290c8a19b42588d330eea34a42f8841d10c247449008d090b7f0954080459f827615442a384af070a0e5c0ea829b016e002409d8a350bee191430f92910cde473c4e881d984b618ea08ac13b107204ec0048a35022a35340ec82350482350c8cc8d3e83b3019c0c3818903b234fc8c381e11a9607c604487e1229e4a1c20e41d980ce02dc2fb8397070a075401b829b01121f843ef914f23a24d6c6a5869b1ab6191433789d12402350a08ac009027628d405b8551072e0e1429f80330b3e075412081f10536045424f8e5325224d4c7314115822a167c1c2839703aa0a6c63d840b070a0e5c0ea829b027602dc0048a350bee061c0c481d9005e073c2ed866f0b7e09040198e0f1d1a01943ba84fb0be63a120ecc385072e075414d82410066060c02c8425172e31f42df8d9b0236023440f81d88b7f0904019806708ad167e09d8009146a02dc2a88397070a151c29f854d0b3e0a6c6f5860d00ce00cc2fb9353011237d43ef8645252247445c8459f806604ec05b8009146a15440c3853f0312461c24f859f1ca616fc11482551c1e38c4032841b81121f843ef914f10ba107420d92030be23b422dfcc3d046a4664707459f827600cc033859f10ee1fa40448229046a092c2a88547095e12c40808e068b3f04ec0048a3500ce06240c39187006616fc8cc920123fe167c70545bf80ce4a2208ac13b016e002451a828b022a16fc6f0411594721f7c8e8885d0fc20a2c1408033027602dc0048a350bee092c5d7811526a616fc6fa864525222e4633791cf13a248046ee49d18816187c1c2853f072615348fb89d10c6d16fe1408551030e151c29f8189230e127c2ddd291095d04568a7828b050215440c381830a7e06246f49187093e394c9488403083a3a042dd85f124ba3a1470785bf04aa366c5c880af02292ebe125813b001228d42a881870a7e062403380651c1e37a48c38255093e30f251cca3900ce38c4125808c947300cc0434a358aa2061c0c1853f0312354c68e8e931cf200cc225840500ce3b34735828b1bda07348c3849f1cb62ebc51a8a39015e00bc02b8d9f251a04568a787c3022a106a735cd531a3a3a4c73c8ecd00ce112c0198551030e060c29f81891cd637b40e69187093e396c5d78c7b147200bc02b81ed1b3e329408d808723d2106a735c067089600cc7354ecd80ce112c0198187031211e472d91871bda39ae1208457a50e13ea0f8c45703e249826d7c5b30802070a6c2c58926d135b60b2817a991f127c3384c6d811247cc92e4c2380ca20a492e49d18d9e1ad43a6878283e3452c978413b801204ec68e8d53006607c47568187031239e430989d11d5a39e43098d1d0066396c2228067267527468c38ded0482113c902413b827607c44d844e19a86387c7078da71ad9078601980391a9504ee0c48385072e04ec14d81f1071a061407d9199058d04ee0f880b703c204ec2fb8397071a274416382cb0c4618ec31b820d09c203741c28547071a15340c284010f621e9c3a68e030a122cac55e8b5116ae2d3c2c1870326d127460f89245136315442a384b8935708d41258e068fff1ffc16d82d515d91ffe57382e116051cde7428ecd2542361235cc6132409190e30a8d471c6238b46f080670bea13ea30ac2410c1b092c6f045ed9ac239ac9308dfe89c3380c172d10d167507862fb853f0a9a124480b84290ce219cc2e782e50ffd04ee0f88d2519f60e5c1c6813b1a120b1c30a924519fe02640359425029504ee0f880b70bee33ec0f086730cde190c2e78189030e176c2ec802f09c234442f6863b0312061c05b85f70cde176c2ec802f0bae095402e8d330e9e403409d86f08bdb11d401f8223248a095467f8d051a1a026414585f5095a471c05d44e19a22349427084751a2a184c30682550bd918366868d290be200fc20183850726341418f81c505160c1c2568c6f103a2094452917f0d721082270cd111a5217c46928397070a0e3429f83930a9a342416382af248a33fc035860d00ae340427a832109c23432306cd091a0a50c4999910524b907866888d250bee0e5c1c681e10c1a0b1c2fb860d1a120abc1c683931a1a34cc3ba8d290bda26ac31986211a5a0d3c19a8737192926ae68681cd1a220e1429f854d1a521e0c2f689ab00ae07a468084f509c313841848c8e935717dc0c38189005e26ac17089d10f5a18da2f6c38507263b8c2f694368c1b0e141c9862304aa18e477194370dbe17b602b832086df08fc68641e19a0a0dbc1458769007e0e141c98d0d1a661dd42f68d29063e0c1c0f0841318cd17b66868d05070a0e4c3ba8d29063e1a9c1838d2d0e9a1d0c636436f8bea17b42fa803f104a45fc20e84411a2907c605b864506de217c30685f7011e19bc23a8c2303e2))) (q (ReplayFast.packedGroup 6 0x15349c7832912fe1444437887322fa48f49578d01132e347407e8d050c064dbc8fb871b0d69265e322838d072617dc7d891f70e160d424bfc44d132d2406004814b1a1201fc68185010a8e15342858cfb0132017c480820f043a25fc07387f710e210f43078997a5de34724bfc50119f60e5c1c28963854234841478af4920f217c68884411a0614042a3854d0a1631fa480c5470a9a002403f850b1a061404585414ba84a002430d8cfb0132017c0a548f18e1e1422445c44f1115167e2808f7c8663186c21e413b8c364042004c0b7001204ec326859f070a0e5c198829b03ca25640f381cd0bba23c433185e104b2094c0f181830a8e0e341c9854d030a05dc0bc915d11f60d342858a3b12c625fc4f78a07147e046c0a48d86866302dc004813b0c9a167c198804d04b219340c3818911f6446a198c0b7001204ec326859f030e0624198844911fa24045cb4331920e00fc004813b016e19342cf822911e20cc44ea84751ec60a2c41087ef26ea265a4eac5510a8e14fc2a684411bd50cc60c3854d0312446c577804b08920a2c8ae83311b15265e004813b016e19342cf89d51ae605dc0bc899693ab0e5c1c6924509520b1c12b88fa932f02dc004813b0c9a1534478915d0882366c26e88fb016e002409d864d0b3e0e341c98257069a370c2df8e311c1e0ccc6394907816e002409d864d0b3e352c69f890708823532483cd4b045205e46a3925f1a7523c609d80b7001223c432680930b3d23ee483845911f5241e729844d1cb523ee2208e7891e3061c0c488f10b96173401748f1816e002409d864d0b3e0e5c0c38385031223c401785d911f6096422b48fb8312061c478802f0bb202dc33888fb0312061c478802f016e002409d864d0b3e08a42a88397070a151c1c6829b04a627544cb8e531c16183c03989070c9a382c254932b1ae5275670b8e790c3601cc4ea84a9265635ea4eac551072e151c1c68906932f0e5c1c68997058e49146c089d50886466a4cbc4a9132e110c7078d750c224cda47dc189030e23c401785d9016e002409d864d0b3e0e5c1c28d4b1a9a19c414d825304b2350c6a98d470c2201cc34c8d5b095234e43a291e691e302dc1cb8385039a176c22b464d8c02013c720459f946a167c0e681cf285e23e22cfc8fb070a0e5c00488f1009a0a6c2cf89d9009628e43268d3a9473153429f804b09de013451c844908b22e2e26e8c3e94730e140c18393183a2e2c08d831d18292766025804d010614fc2a689d91b1613bc26e8ada91f70024478804d0b3e09341218de091e3167c0048187031200bc47d824d0a8e14fc2a6817902ee13bc6c9850b1b7638b471884dd0a02297a2cfc0090b3e23c451c459f946a354c1cb8385039a00740e7829b1bda50bc145859e947328d472d8a3900120e5c0c383850a7e15340c4817909de367c26e893105be00bc579804d053528e651a8d5300120e5c0c38385031223ec017804d053619346f64a35816e15441cb8547071a17dc31d861f0c46241e16392450971183661482df18c904ee004813b1c52241c3068e9304ae28d2306c0090276073c47889071cae061c0c48a390c1a01340178e750886268c1268e348c1b241c09d8e29147200240e788f11cae02dc32285510a7e127c1cb83850a9a0a6c30682250486167c60d804b1832104c3388c1d0bfe13d251cc0090276073c47880b71c5219142a8853f093e0e5c0c383850312094c14d8093005e172c3384907801204ec0e788f1120e28e4114825704a62e425cbc093005d2e463518e5b1bda39e423c803f051617d48e5843f2296107251cc13b1c5228d60809006920f04ec71485510a8e241c08084b0920f002409d8257120d274634c8d5a8c1b35441458224889318346a542e582ca1c5c1a8413b872e0e340c48185200e04ec16380fa8277112409d82e50d4639e22dfc5510a8e14fc2a68d4d051637aa172c385072e16fc14d80b705ca4a4420591ce925335ec1568e1691e3061c0c4840b009e00ba3f1c79f0f0511264788385072e16fc14d813b001202dc2a8853f125238a417289d1093e1f8c224843f1cb51f8e0c18b4b154202d457742e5816e19141c283970b7e0a6c09d8009030e14fc0c485f70fc64a448e7866f009e4e9401786370dba1e0c3d687ab05ca130c49e49299a8634fc1158929239e27460278447132f061c0c4911a9253061c0c489291a961804027802f0bb619c2494c43f25e6356c94889078d46354a478c5d9070a0e5c2df829b016e172c2a8853f0816323a306c28b1bc916fe2a88547096204ec0c48187230e154429f849f039a0024026802f0c1a02dc2df8d4b1a8610fc30d80730312061407d82a723fe21dc41982090466351a2dfc189030e0734026802f0bb2461c30185510306151c2df892911e202d425789010cda1a8c2608e5b1cde250412c8fb103324e6a306cd4d1ca616fe23c89288b770734026802e827704ec73a459f830e06244ca8997005d115e14d86708277384c00481870312061409d80fb054e115c0e69187009a395c017859f046638d22cfc61b00e6082447d883104b221d474984432401115e30d80731aa200241cb8187070a062414d8225051608ac47e8901041200bc415804f22fa3d8c72b413b9c2635440048397030e0e141c68189058a35e41568907120600bc026829b044a) (q (ReplayFast.packedGroup 6 0x3a04322862723ee0884109805f0a8e15342df851314791f0e3e1844923491f0e2a3838d0726153435a87750f31088605b86030012009c32291f70c4e009400b83930a9a07d40f98221050202ec93284750e3619b4a0786b488c7118c73a845d175e394a21bc00900be0dbc21b84510c1e4d44307845124aa28fc6a347bf8bd2107221bc00900be0dbc6a98d7b0066113c04487df10ba10dc6e4807f1c2e186c4554437816e35ec6a98009089e369c756864500be0dbc01980890fbe1fcc8e8809901c6180c0138083027e225c0408eb50c4e47dc21b82a70b7f1914347871b0e3228f407244498c8a482221bc44f00be0dbc01980890fbe1fcc95440e38012017c1b780b7072e0e340c291f91446217c04487e10fbe45f48e885bf080a112415382c504320b2c03f820f01c637b46a98d7b1b92071427d828b01321f0c2da8bbb028610ea071c4050012017c1b78a2301121f7c3f991d123f2183c21d84371ad234fc6d9809901c6050c0a4899b0f7d10de004805f06de183c05b84370d464d7c88c8d508b7f39e42df88951bd11126224836f144602dc42f942d0012020c12f821700fe017c1b78a23016e217c04487df23a21f848be80251bda354c6bd8dc91ec613ec6d388971cb617cc7568eb51ece3ac242fd1f9089e39e4231845d1cea394c42f919a889311244d84cfb9ad24a846fa4449a00e02dc8fc885f06de33ec60985bf089211146144cfba3f20b545664c8f9c2e1a6470f4c7ba2b61dc25d7c4912301291e70982ad1af10dbe05b8a4706de2ebc11480fd1a3a18541218d04948f0dbc4d5c24f148d0dbe5d7822906de185407e9199135531961cb838d00fa0b2c110461580a631921b7cbaf0c2a0dbc6824c658c060a640f94baf82ee05e45d78229184e31942a3854d0f8e025403a850b18f608cc7078501072e0e3416282d9161531ee1198db698cb1f1c7038dbb00de071c6c985470a9a025403a8d6f0a1638c4280861b18ca19348778e351a8e111c9744c659b2614fc2a684ef1c5a13742208ce0975f2ebc613c017009200225d7cbaf1c7208a496f82331c2d2ebe11492df049a08dc70349c3892a483a468c187031217642ed802e8b3f01d425844d98e7a1f2a081c5f306164bea05bc103016e167c6e6807709b1167e2cf8e7d027e386c2a3838d072615342858e3d069a14041998b308b3f040c05b807909b339f42278d20820702dc4e18e7d080a01fc6e6807d1afe1364690859f0206397c02f88d11d2e06142dd8d5700664d8c04c8abd12362b5c3f082130f86050459549c39c361364690859f0206397c4688e971cfa186c2dd93511aad136605b85470a9a01dc73e8dcd0a1613622cfc1031cbe02dc02f88d11d2e270c690807500f201dc6bf8e1b1cfa37342dd8179038e186c6ab92e91b45040e05b859f00f234844e180b70b3e01e469080391cfa040c02f8017072e0e140c1818901121f848a7917d175e16d4307841d1d5211d48cc8df1053a472c06c9340975f02dc2cf8e7d020601e49af8d208b3f040c05b8baf1a4200e470d8d211cfa08d402f861b0b3e373403d8d7f287222aa5d7ce1b020602dc1cb8547071a153403a80771afe0b1473e8dcd0a160ab42808c9a8207110473e40b7816e040c73e45bb80aa124c907410382063aa44688e971842124c72f844311a23a5c61084931cbe11d40818ea9072e0e140c185470a9a06245d78d21009203440bb829d1b9a142c7d985ba975f17a43078039175e1072610c397070a060c0c480d301ae014c14e4baf80ce21848e89354820702dc0818d21175e306a081c10311a23a5c05b926f1cbe39f422289c315ad040e4688e97016e49bc72f8039045230846d18c271be217d471e9331103a20948e88355020635fc2548e7d1d7a019c9ab4c278452234474b926f1cbe00e46134c218452234474b926f1cbe00e41cb838500a2308414e8c2784aa386c0328e7d088a4a8a610c1830312034260dc04901292ebe1cb83850306062412c8009053a01240684b978bea01144f7d1eb239523464f788d11aae12ec1cb838517230a7451cc551030614fc0c480d701a2015424e49ef91a2355c25d8551030e14fc0c4805313de12ec2a88547096201d46908a391c3639f45c8823524ed2e462238e7c947312ec2a88547147201f42584a3f84a2023251cc8d11aae062402984bb0a7e15440c389efa30e127490748d1815a28e46bf8a3f13de348451c8d7f097602b405b806503f201ec4684a3f9c3601f400449ef947235fc05689ee8b77061c0c485ba9473037425d9006946b16240d249ef80ea02da225c44b184127667408dd10b3e387a4eac56907661dc24cbc1490e06375a4bfd0ff07f5258e87a8aaa920f060c0c281c292030fdc0e148d19c36373473e8e3d1d2e186c22588d081fb002407e8cff00f6340c03e8d091a2a34347db883110ea186c02f8501087922ee0c181850b62070a07ec0fd1a2916e61a682330666309a0a5d16d023903f606e85510a8e12c4004814b1a1201fc68185010a8e15342858cfb072e0e1448082a7056234944b1800900fe33ec1cb838512fe03f468e825505363414145890681fb08a4322807f1a06140402f8027089a183c288886f10ea45f445a80fd11763414694860323ee343435487451a5a16e4318497f8c4e1914347807f1a06140402f80270726) (ReplayFast.packedGroup 6 0xbc20e874d0a120d3c0b885bf0f4e13822dfc185030e15342a38509071a0e4c1a78171083a060c0e187a509c3061447b89391226265c4a8441d870a060c2a3838d0a7e06146d740e3870a060c2a3838d0a7e06146d780b70312060c068920f0cd218dc39990ef03c20dbc0c383850a8e0e3429f83930a9a06143a7874d09da0c7c284834f027a05c48039221054e038c487841d1b8636fc6db8dd71b761104959441d883a0ccc19d8e4a883b383c7058e071c4a363c2238862883705dc28642218d4634720f8ce531c164a046b940eb83060624069847501a20a040f885e901ca03aa0f8c6a31cad0766039889481cb011420e40e39c2608947508e351b8e39d474e8617237d022602285f52395020e2a8854700ea12e2030c0b7010601847018faf107101862a381f10a7e15442a680b701c6020c0308faf1ca607646a680e506de002402f80890fc245f49308deb0fca211c3ef885d0bee16fc740925d1c1e188c12a924d18ca18e417d83290e660dc471841d9938602da030c5510a8e12bc0f880b701c6138411085ed1bd2188c0e780830bee0dbc32280611ca6102c2ee85e080c3076402f8060844307c42708083016e0dbc0c181891c1e019435c81d50532088406c80391c6211d420d46b983e2383c03284e1010602dc1b78de903b21ae472941d9806e02243f0914f030606245cb81d926b513860f884e11ce916fe225800889c300240f880e3016e112c34d8e8083e3020c071836f016e019c0f8803301ca13840048d51011a1f7c8e892731ac2188434d8d5b0b7e358a270c0b7010607c401b803909c2379435cc49b241d138605b808303c3060c0c4829901a1039601b8039030606247d781e11bca125407241f1810602dc27089c303e238a22f6c2550c2907c627080b701c617dc1b785470c8a17b4336866f08ea125424d8281053207c4379864300ce2e5c40f464383120614161807d01f507c603381f11bc917b604184e1016e060c0c480d30cd603422eec44b0bb9138600480e3016e112c71480b701c60024225806706de02243ef885d010617dc7d786b909c2188c03380890fbe47448cc8cfb0fc245f431b864326b21cdc3a591e30bd913862708d811d8d1ae6004807d24ea1ae2225c025004e17dc1cb838d0c8a187c2f0863b0c6e1f0c347844b0952083c16247c38a8e0e341c9854d0e0e1e649b086b4889715442a3844b0d1d107620e914b239516fe2a885470892112e07b84b083b311d42df408fa3d610da041c0b70106023c00b800900a6014402a803106de15440c18547095e125406b828103b2019c04587e10fbe45f48e891ff0b6a184c8e58df483b3394c6cd93491bd1023e00b800900aa380a041c0170012015470180b701c6020c31185470aa2005c00487c3058617dc2588495011e0184140805300a20154018836f03b21f848be844b1b2e379498b8e2c889702dc07180830c46151c2a8801700121f0c161801f0bee12c424a808f00c20a0433c805300a20154018836f08962e5c6f4444b86de02dc04492050fc216d430b914f22fa472c6f2844b1b15020e04180170012014c02a803106de060c7058ddd1c1e019c2228089172e1f84140914f26ba035a35cc6b91c3d0766018808a8107005c00480551c0607e402980b701c617dc041836f10be187c0ec48958c36498a42fc03100ca02243ef885d23a249749008e808f87007400f85f7070a14fc32285e10d1e1f0c3f9c66d019a19ba21bc5f52661038e04180b701c610dc87792ad086e038c05b90ef08b6396a231c1cd00a600ba21bc43701c6118c72d803906de02dc0c181891cf2019c3f98ded0532014c06c847503e11fce03384631cb61fcc0288d9f0bea019c01c836f01121f848a78ffe8fe7118c72d85f500720dbc0c1818901122e5c3f08281229e4af406c4463a1de02da225c2b91bea37fc6fc86450d5217fc8fb443781c610dc225803100721a8c23180b688971a8c22587f3016e270c73a444b816e19141b78017112a217c23a8897229e1efc351844a912b014c00b836f0aa2151c29f854d0502225c8be88950fe637aa44bc0610fc20222030c189030a019c03280611c1e35d416180fa90bf014c028805506de217c3f0808c90bf0dbc05b917d10be365c6f285eb03be19c418585ff1ccd217e8a780b70fe6366c15c8e850bfe19c221bc0e3086e466c3f9c36f285916fe14080d888c7483c225c4950936395a21bc0b7006200e401b8699086d08862a881830a8e14fc2a681891bd608847294437830606247318df50443126c072c29901b1038e00480e300fa0394647836f0012038c03e80e5016e088421b844b00662742225c00900be0dbc04487df10ba4bd4157800906de01f403d89d8886f002402f8d531c2e3ab40198c6c8443217c110844f1cf10886228846281cb038c254800901c601f407282211cf2354c70b803324e90886072836f253a0dbc07282210c1e48140198f6a84430dbc07180e5044202dc004807b00fa383c6e192431d1218942248e8c8443002403e805f054e088473c8e0f253a4bd2110c00900be08846a98e170066186c9a142218012017c3518d511c2600cca1c92f481cb112c8e48e9281c7002402f802706de02dc0718603086e39e46ba8d4d013200cc23193630fc21f7c3f6885d0fe64b54707807f1b86039407382a70562))))) (q (q (q (ReplayFast.packedGroup 6 0x38a431482c6a3c707a418e51db83d20c8a8e7c6fb2481472e106885ea39304bc18e51c78ac606428dfd1190385466e6ee88ea93370e241c8899aa30f31b48c1d0fb03453ef66368fbd034545b629c85490945456e0bb844b038544de0e98e3c9fff0f4c7ff511ba7b64f2c51a511982be0c5a87fc8d7101615a435c8771015a19449914e4b8d1a392a875c8d710160ef42b48c650d721dc41c89334a1cf04ac718500d8ece09dc1ce5007877a07bc371831e9fff235446f8fb5944637727d9c15b1f693ea603a80949c63033c7184f7d83de1b8c1914e8181ea3a027b5c1e304b93d9e35b8f63899248e279ec0ad23193bae2b487709bcb37944a84ee381ee4a2a768c18705de4442763c56907663b1c0c74e6781e6399a766c1ed025e0c8a764c13528113b1e89891089d7b01fc1114eb18dde0c82092c125026a00ba756c391058d3aa60ae83169d430c8c69d84f29d3b0efc9114e97a1fe0692744c64505393a161de839106260a6a740c0ef005d39f62cb87989ceb0e441c183971c3539ae1c88383063d399e076802e9cc70bc435a4e5f863e0c8402b81f29cb70bc436991a29c970fc48b04e4188e2193a71ec2ef005d38e62cd815b036138d61de911122520bc42f04e318af2066a192c615064937b63908dec9c5b15242574e29858e385c1654e2584f20b3a51cc53f0aa228e42504e1f87e21d8c390871b1c3744a489b839c9c2f01f44614e1385e20e72707c5c90b8a1cb2705cd9b0649381e03f88c48d5f1abc2f04dff8b2e1e526fcc59b07e61e726fac139033537c634485e09bdb1c6c2f04de984ee11b26f2c711248137861e691209bbb1f6c1fd4dd78b0e06926e8c3d1034937361e180cf05413726341846c9b8f0f0c06791269b870fac1ce4dbf829236ee2c381a29b6f0ef409c80cf033536ce32b93d49b5f04cc2794da385da05741a84d9f8bc21c5410d834e9b370e441514d9786260a8a38ac70b0e2a17826c9c2ed2581363e0f182649b17164425a4d8784e60a7227dc24109f536061ec91da9aff0104875443f887e3baa465c75f11951076221841c83e301040f84c23846a308a6bdc3a728312ec60328bb09abb113c6ae437b87520dea036c06d256d17d62fa91829af3095499f4cfb8dca33ea51ec605147935d61ee93ac93a315d44e849b188d626c205bc5f3016d35ce1f693dc9adf13449f94d6981224fe26b1c4c927d535861df938281d308ec0744d5b877a4dfa6abc041262d354e038930a9aa3011498e4d4d80d63cf23e0c1c90f8109c60e482708ff3101c3fc4469880e11a26a5c3af1a0531b62c48c6c972f0f645cb4a3f8b1a28fa49cc58d127120e61e088388d730ecc35c46438b2e190a2f6c56d0bd9351e022935a9a8701cc7634d3f8ac24ed24ecc45b24e10ae602182b8862f16644ec4105862e041269dc05b262534e61dd93d69a5b15eca004d2984b23b22692c3e7235a4bb43cc4d2187be43f4470858918da068c37d813f0a1934361f88689042244d2684d365280934162ac84c10b45340e2b394229a034604877829a99ff16c42634137826e066a67dc2ed2445323e15893da98db0f7c3c64c65876615a440588d7031e4de48844c27878204cc3758320977708349154b978b0a439a523c58f07da1e6251fc46b098a12d251ec4290af2502a511c58921fa23840d183370f1927661f780f90361274609c89c38dca13c24d8d305093d266e177881e93334fc44a8c7bd22b124e62b684c50b6524a62cd83f30f3a05749d8844a8297026401d814a9227160c3af85a31196226433c90fd243a23de06e81a49157467c3c6489f87d23ea244bc59b07e61e6244ac5370a82218e372939690bf05741f5834c90731b7c3c0483387220e040f1829c903f0b1c16580a126ed1f761de9315063d1f0e1de81e3262a4dfa39bc3a724d51ae62b481908c871a1c38687948bdb11ac26284a08bbb064440888df0ee116fe387875289cb01f490f44e180b213949d244b78cd646a224bc6810bc1122e3ee81a488c71c3494b444b87e64bf2224c48b092e154a20ec0390bd2183c04588d30fc21f7c8a791d1083e14649b8436f806e17ac46941f189be0c2c08e419780a2065c9428998820b041435641e18ae211ac95240fd8c4612da075c1870312118a072c5ff24b102de18581de81071b743c14061892219b202fc0e5200e018404180fd016e03ac00b89c300c2020c0758d1500f6340c03e8d090c36017c1b780b71a32111c979930b113e349443b8d2d1066189476382a7089234ca075c061010603f41b7818524420a9c0728d1901d6342468a844703b103ae07286431c510396030808301fa0dbc05b8183092a270c2dd80d7006201440298d151a220a046808d0508824d22071c0e31cea114c72940e38882111c72b408386de038c004838d00f20e5c03a82c501ca020c05b892901d6024456b40eb91f6193422f8a4681cb0244567408381c6002405b844b0105038e61380b70a8e15344e181e121de038c4ac807900ea01dc285809d01ca23ec30f89b081cb06240c180d10502483c23a836f01ca07c2071c0b7184e43bc4e180e3241e02dc0c4818301a20a0423a81e106de23ec0758ded1cb603962fa80e481c7309c05b89c301c6112c71440e3816e309c4e1920f0312060c06886690c6e1f1c0c38547071a0e4c2a6818501c6) (ReplayFast.packedGroup 6 0x446e87e88e122351e461d0949c82a316143c8414d82a2002c0a654b18dba4492a57d467226234faa56c15d1f7137761d98ddca957079404982649bbb239447593931bb952a60e681cf04b9020e2b98082a94f1eb4200430f82360c3aa52c1e5019a0a7aa51c04901a552862e2868ea93f235440483ab221e0c0c884549d87a6526e1b383faa93321544709386a72b1bfc9ca5493a1fa238451a93db01ba524aa4bc46324c315dc93054958dba1d4aa49c679059d52460ae844aa72b0f641ae82e902fe16246368d8527a6239c06e826710824e54162548f8d521ca2a46c1e12819498633286db0efd49261f69260a35315dc8d487830cbe1994924528d8dba1dfa681c79f2519203e174880f1a050af6106889f05920e4415e53e987d20834a46881911d231b49ed86fb0cf24fa2a46c3df0b1228d40d1948b81ba04fca44d489113d3ab60d0813f27de2eec3c98eaca9130e445dd539387664e4a15fc2f3177509fe15f827ea90f0a0c42454858f4e456290cc3d90e0648645cb49298e2224a2a41c219058952062fe81f4a8ff03749d9c68d276551f687e88e11f7a0e4488d547b84e644bc4728815223551e638b81650a1d51de2fe829ea8eb05942c89252a8e71b843688df0a8e317e437b546f8b32494aa36d10f1ff651ae1859108a8d31b843ac54678756158c08d818ea8cb215ca31c3cd07f544be1d985691016235c897546187c6518288dc3df2235518613994609b7f0f5c6df5461a66a1a3489a512f8d7244bc3b853198ad24c649d0541187de5042a2fc6210e61476602d91d8a727202c46b910f061244221a0c1490b0e0d049c981a2a8bb17e4378480d87c61002187c80d061d516e37085e0a65715a41d9932b0d715166150829d00a64ca2366c40f081613b2363c05300a20c722e1c5c310a916de36685b70d8d37c63418df09337508c4cd54578c8e12e2a2ac3c127ae1e1aa29c32100ae0c7a9b9c19526e551463d19158a39307a48e4544f87b2288c404544d8b120f7c0d1544b87821bac2b98786a8930f7c5114a3587be28d227ac5710946152427a5447a852013418e54458b224472712c5d30c4a3894017544384763c02a20c59b01f21a3497e52778b2249daa1fc67901ba0b22a1ec5d70b9e1cb2a1dc5ff0cdd50e6314872ca86f466c3c742bd8f260af2a19c27927b150c60e881cf058d50be2c9879ca85b0efc6fa813926e54d169ed83df0b124d12a14c31d27e607caa12c6030cdd1e4638187909b3f0bb437186d31b3d49f63b3927c857b0af41a754238d0a1a2c2f0534391c24d0c3af83d702fe43f44708a35067203744248267059550669db82c8a82303e418b940900fe0b128e5c2ed23950ce61ec858918da0ce40d14e138eca384aa05c05100a60c8aa04c2cb058a189c46147e387821b7c3f1427f814e09faa02c6df0f3e34b2764c579077e3b228f1c4d10aa504d61df813523c550062c892fca50f0fac9434e9d8dca3a729f5c6e50aea4faa9b9d3f326e60c729fcc8d50ee13ef62c483df21fa23847de53f3863a181c19041ad835a042a6e1c2ed1b854fae09c9102a7bb159432b877286fb20641be53d7863e180c72f51db84ba099403c91688b8723846364203825e476a100c2030402170a918c05524614f56910801724614f2e8859108a77b15c424e53b78c521ca29dac2ed1ae54cae408932aa76305f440753ad8a6e13ba9cfc54b0a7a13ba9cbc1e327fd4bd630f92f4a70720d41fd53578d024d5a9bfc3a5238d4de6910801724214dde26f8746a6d301d403c82c48f9b05843e653678ec2225c06d859b0c4a47aa971d2e308014d8e1de81ed25114ab61de81ed25594d7e313868ea6bb1e8c200535b8b2e1e6c3cc86811bd94d5e343940ea6ab0ef437486670f014d4e806868ea30f1bec09f9186a6a3092c127823520494d261198ef0a68719e49ed53418766443a99fc4cf0e121b4c731533b9c82178299bc74f0f65460e0bb850ea1cf0ef48734d1d87be16248c193da91ef161c47b49b59e5e090c77649ab935626d468e53358d1a49043148e28a1f70f7c87d50ff876643fa998c2ed069917761d985690bb94cae46f8772a63b23544708b96a62f05dc12d53139d023ee2985cd0f049a347a982c5370a7612e297ec46b09714bee2a784b8a5eb18843ce52f1a372488415052ed8b2212ba716c5911c5936de2ba8db681570e742a780aa844718a403e8222a5d3188439452df8766443c40893b6a5ab01d404a801901f54b1e26a8552892f165c32184970f354b062c383df172e05248c152bd87ba4e1a95bd02f1e0209147f650eb876643aa956c049053543ee13982c5226a037433c90fb14694aa610d82c6a54701e446152a182f20c7294ec26504ba01e490f529780f24b1a87dd0fb27b538d61f88e34a51b1c4444b528b89b64182944c0c905354a1e38b816d06a137d62ba8df486af1bec09f8356a50b159423d8770a4ef4944285421fa7c6087c03f850ea48b0bb4803900f0eca491293ac571273d49c68fe86c8a4c70e9c3b752618e461e7292cc6fb1b09495629f93bd00bd49360b98316a48b0bb480783e90ece367a921c6e5247304cc1914d9b877a366c18e4e358d121a0c71a52238dc607ac191520588d649ec25151f984f63902716ce2d0a1547ce23886810c9d30360d98c0ca3d744748d251e7a482)) (q (ReplayFast.packedGroup 6 0x57363438597095d11b632f846cab9719943738786ab930f7c9c355c78742526a90dc75f04d2486c6ba51618756063a20ec3ef22c10dbe033841c849309241b74d5d806e3572a87c3c52a1d48963a492249b9309ec6e44cfb877e33ea05bc041016d50ce0789432a3f31a148fc5431872e017c32883850541244e1ef8912903f50c440f53a3874e4e8a9e9c3d927a531ee2ad8c7aa6930e949a442f7830e0bdaae2c31f2b874d9418e55c187621dbaadfc3af032156f62c08583179956ee1bf8350ab7307b418e55858a36148452f5383ab4a12ba9a4d38303214c7e090931ea03f17ecac24f03a692407c11a8f02a693092c9a44c0b8b02160c2bf8c0aab6f151425855b58b02160c56555b3a2621e12466c3d1119956c6aac863cab5f164428555278a82549aad6c021002e0342ad5cd2122dd204e40985a2a677074c99d55a989e213bc37695a780aa10b299dc39105e24ceaad2c5490a7613c2ad1c3af031d56861e08786aa7354e447448ab9156168aacfc581277552b61f594acab3b0e241bf831eab3700a400d80d4aaff0734abf55998af61e1a168c8fd05a2240aacbc3d3119556562a2854f095d564e2ad855918a156462ad855d1559563e1c882ed1c5137d61df8df4ab1b034c0f693150d8d562e2ae855915454836178920c9b8706146e1558980aa13caac3c29927fd4c2e985824b049e38eaac2c0552311560e3948512ab030e940c8557f83a20a72abec65100bd4c7e268931eaaf72a5c1698a98aaf315642ab8b58aaef0a34112557582ca4cc27abc28d05163d5a3e2d18108521f143028322aae717e42fe831eaadb55b45a955338bf6462266ac6ff0e06335290bd217068533d657e8b1305a62d22600ccf50a3a148c6004cf5980614546044cf399e614742918cf099e733d428a8cf2a6a30f04a0787869e1314dca994ef7a6a23bdc11b824d1ddd3bde9a88ef704663c22963c2ef258d39162e48e44a58f0e5417892c6aae315e424e556faade2acaaacc1cd2ab155be5498d4b157d55b625e8b5e80bb07a402e556b885a00742f05569998e149c66a46758b9a176c33a4ec58c063b1298fc2ef263d559e8b582c8aacb1bb418f520d8db24832ab1c55b0ab22d82ab0cd3b09de0c6c276555f8032005c07d555d95ae2cec16b8b04aab7156c2ae8557177155660e7825aaaaf202c6a555558c0210a2aa9c3ed0e365312aa8c04d0129204e40981a2aa9f0ccc2184e9787a23a5aaa6c04d1f513e2e3b182ed1f15552e0d4817aaa9304bc0908e80aa8f07bc2fc87dcaa8b04840978ee2aa87180c191554180f601f4998553f960e0b4c578553d8ab6498aa9dcdbf165138f68948e3d073954e644085a2aa6f507c5b48527169954d62e885c50ddd54ce29d84aeaa6301ec03a817aaa5f2ad455d82d715611cde39b83a7224154ae2c183d109153346a958cd10a42332aa96c3cd067d2ef65de835f17b12f565e8836117a954ae2938523198954a656e851d15c1549e2a484b89d630c8435493f31d6154961d183a715f5548ea33927f1b7d516e368945aaa4312d42a984cb28454a362b9928caa3f190c2cb951f0cbe469aa8fd1a9292e0dfc3cc53bf9a5a4efc9e3537b86b64deaa6bc3bb08013bae1d9880b11ae1ae477580ad29ad5466a8c91592a3e2c32a71c6c129c5547e1f394d905aa2bdaa8ecd75225a36caa8cd51916f62c8459981b52a3a2de41dd840107c606ec5868ac50b1205fc59983d915520eaca8f8b770dfe4f4c1558d84aa3f0eac586817f16660ba41ec875f01062d9ca33880921fa21241558a34aa3b06d45628589075a4b045b785912a3a10041c6838f07c62c346ba88e511ae36cc69f8b5d03c22d9aa8ecac507720edc5548af7295e22445b388d509923482a8cd21307020eec1dc83b72a31546e8968770aa330f845bd8b7915522bdc44888d51f7a06d4562551782c208641a95515825a066a6b1c5751ac5023e01c808eaa2701fc8b45289898e12ca1a3c1e5251104261a38108804700a401180fa8d5f44743578552aa230be41ce550f8cce1b6c3c04e398c6e097270bc3f31186385c71c41098212543635882f8aa170ba41a0c3d7068141fe1d5856320fd54262b984ecaa0f17fc37b42bf82ae0afaa82c6e5269d38c61e18e30aa07150ca7741378aea0f0c0648136aa030eac9ca415187b20542a3ec3e928f953fe4d8866ea9fb0eec1f094a6a9f70eec04154f981ba53baa7bc5911a4153d61d38770a9e7134408783950aa553c613483a90f911dce1d68772a3b7171430191daa9df131c6c554ed84ae1d5a8c3c3e9041a0f7c2c48bbb230e0d3a25bc3c5096d53460f294d0a9d70f143678782a9d30f141ce546b89523fca887d46b221d539e14d864529cb180c33654e387560c3ca3354e18056009407d54df87da165ca6a86810f39537633086671bd94d9e1f98763030a44a49b39150a9b71c3c92954d9876e10029b3c66126cd535e328829ea18b0f5486254d58b2e17846f686870f39534e3919252a9a3033414d54cf87ce1e9c20054cd8d66134417c54cb86b2518aa64c3c50cd65164892547b87c60edca3d54c78dfe170aa62c2f5069d530e10683e921f55306174830ca97f0834a5ec3e9226950de1e99436a97737743c754b985f21ac43aa42f78eca0bdc1ce54b78052006c06954b588ce154aa59c25302f5) (q (ReplayFast.packedGroup 6 0x18c3e9874d010e3c4c227906e810f08a412c825720de3fec817844700e6186c83d864d24de42047a781dd103a21746a6925d1eee12a484340638e9a018c789808702ee3f0a043c74d0fa6018c789906f03ae1d2c845886b0c421ccc31d8257205e186c98840638e9a13ec7e180630c263d3c01980870e9a13ec7e1906f0a02018c46446138e9a13ec7e1906f0a02018c3098f770a2221c443988770fee48f43f48087011a000c002822901ce053c65182a706524f8c81746138e9a1f4c937907b09f63f0c83785010e96422c0eb873310d631dc442888d23a21fa43658d53011a40bc30982290202421a651c6cb10ee1fa411a808c90d7135c26f918900b23e6227dc74d20de1d3403384fb10d640ba27dc7d30e961d34845916b04aa3fec2f9803709f63d3c93790ef20f61a84840486b8e9a4d1c11a806710d531de280852e90d705cc94d8f988fa71d34830874b21161f4c78989d910d61fa401c8c77010e019c8374c7980ca4aea3e9cc770e961d3484590610be24a2c0eb862118f241ec6518f4f08f2106443587d3198618ea365c61b0d95330e114825926663fea651c74d18ee1d2c8459061194642046618ffb008a495c4308cc704ae40bc7b4906e998f422c6618ffb008a495c43587d310ce1ff42f88cc703be08ac817916b02f23f0c9678f98998f422c661914b1ff5330e12c861499471d3463c86a120f531e60eb86210c7631dc3a6874b2516418411482591ff63544140828d051642047a784950ce634b406b4c778e9a320262fd06308824172452d0a3088242f20ebc74d0e96178c2fe85f70bf6065c0eb8c5f108a45f445295dd18ee1104022906f26b2432a63bd06121620c1c14681da98bf065c2fd85f70e9a229447f81d7032e18d42fd85fd0bc61d2c310874d0e66577462f8441008a41bc865935918a2136c412865723a9317e84b906121620c1c14681db103a21741ba837105b60ca46a192a3206d30b636485bd25c12eae146808891ff075c0cb85fb0bee17f42f1874b0e9a1ccc47f8bab185a3cdc7768f1318a3011426d83072bc64d62616c74d0bf6065c5d58f1c978747f40ef48ff91fe3ccc22d90ac911322240ef48ff91fe2eae2278a1d88b6425a47fc6590cae3bb479b8f1d09b602241adc0451859075e1ad85fb0bfa1d340eb823f2001075e0eb88ff0cb2195c1ad81970e961d3422085e31786314486548ff832e17ec2fb874d114b42b422090c686b7065c3a685fb1901075e17181d711fe2d1a0ffd05b08b63c120ebc19711fe17dc3a5874d251a543c3bf856f05c60b7c63b852118f1065e47f86350bee17f43a5874d03fe0d6c6668c3b278e20e4946950f0f0249845d58ca3198a31d4661811b03ae02d432d8f8d032e3d0a1adc1ff0c6a17ec2fb874b0e9a0b8c623928d2a1e498461f8c19187a196c62f41ff8e9a18843a585fd0bee17ec31a88ff2a7207fc1718ad683ff17242f186fb194607fc3888ccf06b62fd463688e51016235c69f8cc509e604b4088934117550d6e0ae83172ab907fe5108c3b1946287437d8cb106b60ba4830908b21023fec94586bb0cae194c6628cc31a8e15c443084ed114a13240ff8731198e40bc70b834117e954e6a9c9243198a317c32c87dd18e954e617082e30fba3062945d28b2115466e8cd93ba989b1604a9c93ba978717ec2fe95dc91ff56b43a6874b0bfa17dc2fd88ff1786320462655ad8e9a1d2c2fe85f711fe2f0c62695db2b5a07045bc55ad8a42146c5b58b7324861c5c592835b166d56ae8228441206d564e08884f299034184220906e989b576c62682df1901467e2c185a3233e31b2971c5410b65317e62f90e8979756b460d4bc38e9a17f42fb88ff17962f0a8ead17f0841452e18581791f312f2e3a68bcb0e9617f42fb85fb189a19640e08aef0cb22bdc28d8521229522ae2c088aaa2972bccaef8af498a715c42764c51808a136c1838c50979717ec2fe85e30e961d345e586590cae07042638b5d189e089485190db183a011426d8c51a3aa1082627c4c31695307611290db060e41ea5e5c74d0bfa17dc47f8bc3a10208fc80c48ff8c6a17ec2fb85fd0e961d345e58bc312721d343a585fd0bee17ec31a8bcb17862b7c47f852115ad23fe39983f711fe196456f8c1d189b0edc9714c1d9832307428d85712606307a616d14b08412f0e0e08bc30cae0fdc39988ffa1d2420480c90ad060e011447f9358978730b4aed8c3d189e312cac984c30a3631340da870f099256f45e195ab18a530b662886c52bc230b4af2c3b52b3a1002af0c65718bf136c8564c5198a2195c8744c51987a14846274bcb8e9617dc3a686350bf657840e095db188e314425f8c5f2b26146c2908c5b18ae06d438784c91796318cade95ab89da14dcad555e3a3fa16daaf0c6350e9617dc3a695db188e17ecaf195e118bd578e3a68938abc3146c2908c5b18ae577e2b89302abbb40242209000abb70eec3c055d98f5e1e0aaebc56b2205382e1de81e31c15493ea0d866d0ece493a93fd34124fe068a9a7c2ed269d266e178899aabab1b7cad0559185b62a62a4bc79f251a225c32f9496ab171574aea8a9f2b22562caeb91252ba1547e3cf951eabaf15745508557154a564436e8527155557562ae8557154a5644a7d8aab0a4e2a82ae9ca9f2ba30b8454b54fb8f5a53eaae7c3f10f2d) (ReplayFast.packedGroup 6 0x140c8088cbd1b3a13ac3aa47e5855e324a39dce510e763b52382c7390e8a3932364c6991d3519fe22684591ca917a60bb825904a6386471d8dcb045239ec30d81791ad636822dec25904a617a411485bd10ba38ec70c867f0d4b05dc6e5467f910e39ea2f4c5bd23a221741298229071e0e540bb834d0bd2184433f92e1257238ca33fc7650a8a1d8c2a58dbd0cfe37646e2850b00e61cc492e86251ba519fe9598dc48bd3094c0bb85bd23a236e430b92b91c21179671980731c1116f6457825304b208a42de8e3b1c3239ec959825904a608a445785bd1c3239ec0ec82591d6e094c70c87670ec60a9c15785e91d5d17063b38765039a102c30485e08b7b0e641c785c10b7a179415382c50cfe1a9435184a91c291a960ec80e91ca919fe3b087631c6638bc21e87330d4638dc72885b10f6517962f28e331c121a8c71b84a9250235c230bc60f0c2238422f2c7670ec617942f4c6250d1d17962f285e901d239b22f4c73b066a0dcc2f492b51ca917967088e0d1c4e1cec21e45bd8ece1d940e6840b0c12178431285bd0d3e387432686a31c2916f62de869f0d4617949598e7f0c9a39da2f2c0350c9a3a8a2dece4d1d86179435185bc8c271a6474145c18d32390c710869f1d7e03a4732864d0d463a6a2dece3f0c9a38da2dbce7b1cba111468f452d8bd2179c73445078c3608ac6a69105011113ee1dd95d8895b01e402682530129129e30295d6894b046c5a6448f8982195c63d44878cb619645b0443d8bd2110c919443189b617c436443f989fe185c38243738c2218c21a1c0710a0a10f2197c67d11950cae1d8865918f50bae3b18e348553160c63d41978c7e065c4464209878215bc9e142079016235c471910883ef0d84a31418188d646120a6c28d048227ba05bc22d1acd003e3a688c9001e02dc0a682572b5505363a6800f017f13ec50e8f26816f1ccc3a6874b00c6232400780b7216208a484b84fb04b257741838177029a0ccc7e440b78e661d343a580631192003c114862108b6110405b80871d223c9c74690cb04b217c426d95dd008a0c1c9ac881d1046209442e88b9118245fc36484210b8216f435284751a9a3dec26384a9094e129486482af0cfe081c3c483290e62141c2d68552816f1d34464844108b602fc05b82591e4d02fe3a6874b0882432a05bc7330e9a018c464800f088208a426d95dd1f9e0216183803c801f23243a6800f010a02dc223887704ae411205bd04904ae21da042c00f119208a403181d70e961d3443b804f04b246240428c1d21b6135c399803d02ee3f4a042c00f0e9a21dc0eb88c904b208a4031874b0e66111c80490cb060e17cc042881d10ba21dc027918909ae208c46086c90b7a4b840bb8fce810b076c256828d1ea643bc863403d86660dc4421803d10ba22a201ec845108622fc42e8c2c80670164027817a801f49bc464822900c6075c3a5874d0e6602dc01982590c9a003c7b08f531e8a3d747a483070be60a340ed881d10ba221c0bb8f3e801f075c019804f231249bc32688c904b20a7c399874d0e96018c05b800f20b23fb4183828b24862ba2007c1d70066013c8c484d71e7211d432688c904b212ec11480630e9a1ccc007803d0109003e0eb8033009e462426b8f3908ea193446487330e9a1d2c03180b7097608a40c0800f219643a414880bf02ee3f72007c4d70e660c1c9ac8823108e23043fe88210fde207442e800f02ee184a007c073001d06060eb804f2312135c79c84750c9a232412c84bb0452018c3a68733010b402480c828f017e05dc7dd40338e661d343a581d700c6232405b926f04520bac1b9806507f200cc41482eb0e9a49bc1fc87330e96075c03188c9045202dc042803306e60194611927b10e2393c9ac408585d61d3493783f900661ccc3a581d700c6232411480b706e60d0c23a80651846135c21280850fc21f943f687fb22fa22fc423935910e2003c17d81f705024dd4227888509523dea007c00f041216d42de86c8801f0dc4197832b055216dc1ba875d074e0b4c05d80c10302003c2b48849023a20240c743f9889e3d4a1a1cc23085a4604018887126b220941aa834286e7113c82243438062019404242eb8e9a1d2c611873303ae018c46480b724de18847938f011dae34cc69b84bb04521ccc12d9559175e49ec8c08f3309ae11d42478487051e02fc77281731dbe402c88183090a82132c357814d0652469c398414da37a49b205fc0730a02221c199882b105e1fb491e884722ee05340a783730a5a00140079375017e1574a9540b7a4de08a412b919910e2308c05b8059085a3ebc23a82eb006e4d6441088250fde0d546d480371ea60a2ca1342eb9dae3ccc0ee828b007a208421887ef06524dd476c8f410d2a3cd205bc7d306863b7c76b803b016e10c441182eb265d0d0e01b8c7726b10bae1e6882311821ff440e85f303f21bec63b8d311a6a3b7c76b83f909be07c414586c9001e03fc17585c11dca0d0c113883f054e1f043e44c77904a0d5441187fd1aba3e8c0f8800b1afd308e79b844f219523260eb888d8c4218ea442d0451846432243bc877089e118485e48779e5a111c79348719dda113c804486ba56e08e41168eec810f021c85e8453212d1f4e18283071f55184e86590452a9e3f3a27dc441089e3c72043c4471149018e0eb86210c76)))) (q (q (ReplayFast.packedGroup 6 0x22a2002c885261622142888039000a181c9b788a9115a219c005824d1b29219e01c8511110a00149b78607115227bc456400b8a2200e4442804d000a4dbc30388a926520bec456888310c2474443387fd259a002c96e48ad8e6639746d084dd02ee372c28093110b6a3cc2352c4ff22821362002c8850a22001472e8eb30d4a38ec3a185f10a023cc4294c1791b410016002824d1c8d001600285290a22183c39f82371c1a136c9884529800a05dc6dc823b1b79054e27f91430f9500162a5853d09da001439f88850eaa09342a2854b0a12393471784ff115900163078511007245ac00292b90a51001601c862925460ca42a5854522d6142c37d873f097614443b0876310de21cc8a7923d22ee270c03889ef09b6495c002815293df093471749c3807245ac294c24d1b79054e2808cf10a5233bc0a9855b233d23263b087630f6523068e887670eca268c2f086292402383245ecc47187e1b1461545059c761bec2a2838f072a152c6e5851306a2141419b8c3291730d3c11c91cc915b136c67648a980721d943b0936f273e1bba442c885007217f4980851107320e3c8cc82c7160a22363b1867d16ad222e624867d1851221601c85fd2602221428880392332388411a8ad6910f0abc61448858072221caa68884910f17f4288803907320e3c98091991a4e342c16382af185208cc68748858a8a00e42fe930125f516e63b387610cd9144628885b924f6185a438c0390a9e14f424f8615093916e643885b90072015c099948090ef21dc68b84611ced21c62dc803910e218fa43bc44f088e346a438c511007221c48ec861690e314f42a589c28b7316e428885bd9a3e113c73d45b98a22110e232844d1a2d0d0e1a18d170886344a288c51100ea151401387670a9e1d940e685b90b7a39ec2fe88710bc116f628880771b8a01e47088039071e0e543fd823b06660d3456945b9889a144403a854500ee01e401c854f0b7a16e4438c61f097116e61c78399058a35f470c82ad1b9638641c783950b7238ea2dec511004e1d9c3b281cd0b8217842fe84411cb9144601c955088a3117c2238e7a83b3076422984411ced076672a84471cb1022e69d860907320e1c5d788bd054100e6045803903b209542de8d1708ca39ea045c03903b2095473d87650d3e1a6473f8e830c062484913406189fe474a01cc2290b7a00e40ec82551a3e022c687874508a222bc8e8860f0ece1d8434f8d230c0619b403084751a2644f496e4451a46610f42f180611a25022e0ec82550b7a00e42268d1e8073113c11490130072170430592988073019c22881d904aa397401c808b0fbe47443f0914f0a22276494a8eb31d6e1d2475c408b8452022a288c0670fbe474428892731d6d1446033884309f21442228c4510c1e019c1149206908b1d943b1862906961cc2421c7650ec61f96314872680c31d9c3b086a30d3e346c0308d228bd31cfc73445e58d3e39fa0ecc5bd03b2098a19dc7650ec61c9c39484f906521f920ecc5e90bca15141c783950a96076431986210c3e0d3c19d8509070e0e3c3b18843080221144388cb9196a1bf476a48718ec60d846678cd51da921163b18cb719d2338c3818ed490871d84414c7630f66184e0e087b486770e541c7834f0a8a152c2278e8b0a12210a0ecc1cd0bfa17a42f2833b0b7a1d9c3b285c10bc2076472a80390c2e08a43b287630c2620a43a68e908c273844745928310620d545d841d98a8a0e3c3b183950a96184c2228845069e07645258a070e06142452041d98452389c0ec92f31d9d211630984450a7a152c422874d0e9613b451d84db1da521163b2876310531c9c0b287288fcb4aac365461384521d943b18e0d0c36184c73687e50e4e1ca427c83290c2e49b493393708fcb1d3473946139c1a08a442292828bd317a42f285bd1a3e345c3f285c10c26344a3f2cd0b0c3601cc1148399071e1d8c1ca86330c42187c1a78d2f058e349c9018335055e20c43f288752659184e2088d171a16184c69786170c3601cc11487650ec620a439388ad0e5120a63a68d368c27345c6858229066a184c95a45e59c6620a471785c10b7a343c11485e91c76188430f8e4d0bca21164188875252920a62de82630b7a343c71984451c1208a4414861f108920a67048229105221169798e42905308a40ecc7670ec61a3c15381d88bd316f4a15434388a2117472a433b872a0e3c1a685bd045215142a581cd04c617f42f488290c1618cc30f8513067634bc7268e271bb2222c745433b9dc20e3c1ca834d06760d0c421c399071e0b1c3b18e111d060cd4421434387320e3c1638763068636e471083370a0a1f9433e8cbe86871d8c9018335106221d41a18dd310870abc3f2cc9519261bf464b433b87320e3c1638395069a38246de8e331c860cec28287e4907f39cc2228d36905307341ca838f069a16f413185fd0bd21d9c3b285c10bc2185c2a2854b0a260e541c7834d0ec6281c5208a4b10431c0c7268e270666376230bc6131a26113c72a46138882116c68b45e98ece1d942a287630c421cc4a0e85e08b7b094c2de85e902ee185c1ca838f069a1d942a287630a96142c3988625089a184a3fdc44d1c6517967048e430bca497230bc1770bd216f41298259045215142a585130c2e0e541c7834d0cfe113493d8e331c22371474587050666) (q (ReplayFast.packedGroup 6 0x4bdc9b08733001e427c85086a707f3480c19a882f10f20fe23f7c7690bb2172c205925d105645f434a89d5213623743ec866f26820a046ab45e98bd2102c412463d89ea24843f7817702f2174c2e5863d08a6116422088618c7642d231ec40b010e174c2e58861211a3f1c2268501213218f43a7800f09e6143cac28a7090c3174c2e5840b088e117c31d908e8fdf13d4490840b0fde20964128f15088e3c5a412c45308823c7a3f7c4f5124217a622d85e88d971b2c9a047e185da0ef49d744f589ea25022bed5b31a9513d63f084bb0816131c2be889b1016235c9a086b92212275408880ad0d6e194427a89308f9f0edca67457d924215a42d185270a3615f42c087cf14ca297c3df8a6e8fdb07240e587c88fc3248429089408fbf15a442989d48f9f102c207915d0d921b323dfc40f11e11b362b886cc8bdf1efc2d885ad0bdd1efe20590a31cb2395c39f474187a60fea39fc5a90b5e4472365d13113a91b2635b81111d8d182632880ad0bb917be2058e6f1ce6169c88e45e988161184227908c829b17bc0a645c18c8a192416545b98b8a173c33845118be601145e1843080db026403644fb89924eb49be44e38dd64d3a217c3b10cb2156c3b841f1860a010411f8e79218605dc7e681f10f9e20940ef843726b217bc84790c109c642fa0f8c0ff00824b3c0f8811d211e430426b842e89cf13bc9c884f089c712442ff842909ce138c3ba924f0cda19cc2d286490b2e0a941db8d0081d31914a50866c8117011420f40398ade13ea002c7650ece1444002840b0c12170407480391c6e221474a808b23ee1b22045ce15049a39dc95986991d46189474d40398072022c002452d8e26142223cce510e8a3ae223bd2b91b7910fe1d9912113a910f673f84ff0069105e74184ff1d9d03a635180e8820308dc1268e0881d300142e0803923b2144493d80e90266135c17d8387072a0c84372863f1c7636840808e190c523adc39e86a4820308cc95992f31d6e189475740e99cf6187c34d8e828017142c3954005800a002c25d88710d4203a473f400b800a002c20b8e7b007217f468b930102023a0a20bc00b000a39ec0028e330bfa144401c87670eca073403885e10496268a038ce33071e0e5431086231d1622e4708400b80e2002a20ac73f0e8a391a038c69f00e1040602686790072153c2a28fa9097103f60bc8d9c80e3001472a8e7f007203f468b8ec5050218546a7803f00e239ec28880e908ea1efc43287ef26ea55346bb40fd807218546a7803f00e239ec30185110eca093c34c8e8301d203f423a8e110f7e47a463c40fd9346489a038c0390c2a353c30185110ece1d842dc8475284a0a040388d1701fa466470840fd846a019463c87e10fbe1fb442e937524ba35dc2548e8280e3144401c8399071e1d8c07e93011c223a0c163888b046638ca005ce77000b0014aca8071000a002c01c854f0a8a12c40808e15046638da038c4150016001443880390ece153c3b285450ec6073420b80710bfa187c2f0801f263616e434784b1020203e421e8e1d046638fa21ec38f0ec611dc52d90fb130901c6002887101d201c43508eaa80e3001443880e9082e1054288803900e2040421e8f6510c24744900869d1c3910f60058039020210f4029843f049e3ea4685443f846e002a21ec2371a89105620a8417800a565220ac41500720404706800b046638ba20ac00500e3153cadb400b80e2002c002841480e3002c00288710ece1d842fe80710cda398220ace590d463972038c00500161a8472c400b801604449cf851100722e2a005c0390a7a152c005936f09da01c4005800510e203a474c803926de3a7c3b084db18ae195c62540e98ece1d84a7240718072002c9b7800510e21d9c3b0807108ee03a42fe866d0bfa144401c87670eca073476092c90bc2188c30f8e1d25e63afa074c47908ee00e49b78511187e105420b817901d235246af8d5519fa1d04033843f087903a601c936f0c2a38fc7558ec11a461d0446940718072001443885111879018634f8da4801736542888039070e1d841ca81cd273e002c30393f3117a36aa005c5450a96002c2848dad09fe3102005c0610a02002c6c4861b22d63642030d39f0a8a152c620850b22d6364403086cb1b4221d445a80e880c31d9c3b286210bc20cec4d2874b09b636aa005c7650ec613e42808d8922d6364403991ff256a21d419488b50e6203a43108da0800b144401c800510ce183c296936f00161ccc03891c1087222bc8e892b91b1201846d6916b24023642030c60f00c101c629686070eca00e49b788670c1e001428887670a8a152c0e68d991c5e17a42858dc100e2140495c8d67134e21cc70685e1247a18a495783371cd917a6296860700724dbc0e68511000a36640bb8d1300ce4a6c3ef91d111824a54736452d90ce183c002851100721d9429e87610ec6152c0e684ed0a5a22a42f48e690c6222bc45991d1108e4ae46e0888309be36640ba8d13117a4a549b882fb1cda13e471788c106e2171491f48838a9614f427688829153219c002836f0c1e144445484db09ba391c6958dab0e8a05d48e08dd5115e474495c48a98a9614f427680051107144401c8c3e90cf00144428511007214f42a58e5d10ce13b475984db187d219e4428e5d000a144401c936f273e2e2c6d0400b8c0e) (ReplayFast.packedGroup 6 0x3b5439e84ff19c653b46204a079d2239440028e05070e15141ca854b1bb6142c28081791b620c741828ca683bb007c0e787670eca11342208eb91ce6188c2fd85e0816f00147028e51047e05dc6ed8e911f6e02dc415917d000a3814223844d08823a9c75c8e7324de19346b281dd1d9527e61c783950df60d3c8e649ef803e0a8414e80a122c9270e00f83e904e60bb48078ed1031250c4363802f2a82520a4d3c3e7285d26961c88383063923fe31f862111fe18ea4d1c01f01d600224c2c01f2aa637c24b5c12b275d25a636f93fe92830e940fb49318b1e1e523a0c3a50e8124863d684b691e30ba490b48d387c24d321eec5811ae90cbe1ee832e904b0f9c41248c1a1da0abc82b48bb8f4646b245cc7ad107122ce12882471dd916862d0823f048608ac81248ad87ba486a454d11b22dd22760028de709b637f2445c0052aed219e1cc886691130f4c9c54885870e0e64002829a91073f7c11a8ee890ff0ed49094879851a3d1243ac4bb0cf2565a439d51b27b521c61f394d890cf001414e445588aa500a0c6c111015a06322dbc3c127810d0e1a185b690c30ebc1478190906b00141cc8387053920961dd935c90270e9c6d947bf8982313a39fc87f11391b36aab889a8c330f148a845f387e60b322f7d0fd1b7d17a698b834c8bb31bfc01a45d38dbe1eb469645cb87d6368a2dac12d1c6116be8859434886f0f4c21b45ab878e066a2d2c3b52751144636f84fb87820c8221bc3a129325272210c2e906ba1c041a0440f906a063a206c2ed07c20d32205c1e306450fe61da83e708010db60f1809483ff1b946d741f58f5a535a0f8c25903e907660db80fa827715bc2c787a10b65007e00f892081c71bdc3ac40878b16142a00fc08701c6204c00f81ff0816103c0bc915d098d038e20785e92b5d010e1f191de804f0f8c89a401f803e17cc220845908a642d200fc01f0b56114c2208510803f16ac2058027003e07fc114825904ae1764818905b0086102c0bb81791f8a46ec7cd40438816009c0ff8257206209642ec8229003e102c2da905b02ee05e47e28f9b06660104182888906d9009e0ff840b088e16ac12b90330c36102c22381ff0b56317c12b9033045205dc0bc8fc71ad63e7200fc1ff0ba6172c205813b003e009c22380430be6317c31d863726c208a412b87330e9a427c81990a10d4e01cc1fc4043827607fc205840f0b62131c0bb817922ba07c2013c027003e102c7298e5502760fdc206813b003e102c7298e55004e038c26383f7081e13ea013c01f027607fc2e985cb081617cc846905b0b5e18ec31b936104b2095c3a690930bb240c484a8307066a130c4fc88251425007e2e985cb08821164229801f0a22218200fc13b010e116422083f703fe174c013801f0816103c0bb81d9012a22ec21b817900864d8427981f1ab5e204a021c2291f9a3e8426e804303e24014129903b066601bc80892af0b6a200c8a7917b084113ee27d87b90b2e17bc0c0881289f71cfc2bb94451025103607184c7081a103c3dd87bd0b2e15dc2a94437888204ec30c85d30b9638cc0718637098e4d843a687bf0d9a204a09dc1ff004e007c04a81d90b4a08a40ff840b010e04ec84b845902ee05e48618fcf1f46096412b84dd2bba56ac27d8305086e0ccc293934a827708a42058441089a42a40bb817904ae3f247cf813b2b5516962058c8083b3146c28f84f903fe102c2078087102629fc0bc873f09de2a0c2ba81d90b4913ee2058a6109f629c230cc40b0c321104226905e8c33102c832845920b517ce20585f3211e117c84645f3889a111c84c4507851a141a2f4c17703fd0af61f682bc8bb3102c8d582248b57007c013809503ff102c2f4882f0b5617642e985cb089e116c31b863b0e6607fc05f800f26c2425484985f30f7e204c39f86cd0cda219c84845f38d4e08a422d844f0816146c2908619206209547fe80370be64d641839270905f113c232845b211d1fbe220844d1e311cfe36e882e8bd3102c39f85d30bd2110422c87ef1e41219e529865715051cfe2f485ab0bb2172c39f84f90882146c40986cd105e294c3368a830cae3c8a417c40b081e5422412d59d23151cfe2f485ab0bb2172c205840f0882209440986cd09da15cc336873f1e4520962e585d30bd2110422c8f210c6e3c94205840f104a13b429b800f0a1120962f484db1261204eac28a710a2e29823f7d361017d1efe207930c8e7f294432b8a788bd3102c2e585d31e2a113478c8637017e16ac2f4800f26c23c6c27f873f0a42131c36689308e7f103c9868a708bdf165c3df45ab8816185c2f485ef0882113c68885aa8c7b116479045ef8bd2102c30b85ef1a2a16aa2f7c5e90816185c70185ab881a103c2f745a58816103c28d851712d63db44b444f58b060f5c40941d99242021c27a40e3881a103c2d285ab0aa5021e2d7840b03b2021c07185b108823a320ecc5af081607642d884411d21021e206840b081e1cfc04385ef8b5a169c2a945af881a102c20785ef0976021c2d785a903b2038c2a944f5924213d431e87ef0a22130c4a045118bd2102c114908d08b242d412c9063044a102c8468459216a021c2e985cb0c6e4d84399800f217242ec18386a70a211fbe49085e90816021c11485d30b96111c220844d2132096412b905d044a40cc03987ef213a))) (q (ReplayFast.packedGroup 6 0x1d8c2a587310b8a01c2087c62b0a8a1d843b1854b0e0a143408787550f6630d46308c590d461c0c2d88ea2821f152c2a2850d009e20fc31580050ece0e1c3b0839526ca50ec18e88cf0ff6043c418849308a1043e3b18c17184a307c60a87030299025e1c78395016e01bc0bb834d000a18ac12e8101012e002c33f810e801715143b1854b0e92002a087c76318920e3c1ca834d185e15142a5850d1042310204bc38f072a01bc0bb834d000a18ac12e8101070e14f43b0854b063e13b404b8c2f117a391c71183331ba9025e33f806e811f3a1c1838e3280e34bfc8c4406f811e01bc3b08765016e043c04b80050ece0e641c38249038a01c42fd85f7053a152c29e84ed000a1d8419a811503ba0cdc6fe8de708b622f20eec54b0a7a13b43b08e4703ba22f219bc337051a3984760845b1eb50cde60c8c15060e116c7344115866a00146878d07111604546954335800a0cdc687823f1a0d01c63b28767038a01c42ea863a80e3007c3b28767038a4c043a687610bc2188c19a883f068620fc1cc838f0c460b1c2a585450a121d943b381c50ec61cec038887724de20c419b8c251826307c33e8416866f0014120824b1bc501c63118399071e0b1c39d87650ece07143068071111a0d2a19ac39926021d843b2810f012e00143b3854f070e151430b83350cda19bc14d8495095d0cd61cc838f058e00141c3829d093211e419a41c5803e55640e242498ec220a405b41dd9c5e116c687410f803e00143b38765070e0e5418f95730e9e043c2f0862304b618fa087c5d52b6101be04780b7000a1d941c3838f0ec20e540bb8179063a092402487c7069a043c037830b012f1d3ca2e406f8a9615142868005072a0e1c18e806f012e00146f18dbd1c12393471981dd118d025e1c78395069a001419b8db51b8a36e46ec81dd00e6025a19bc005066e389c7008e8b03ba186c6b54337866e140c64f406f800a36546c88d8d1b1236b411f806f012d09260028395070e0c7405b87670732153c29e87610ec6152c14d83431062092419d8f3909de10f42fc830b18ce31ac2098e6909be3662185c005061510f63b08767068610f2185c30b1bc637f41848d8c887b1d843b28005072a0e1c18e854b0a7a13bc37b843d113a0c2c6338c6f0826195c730430ba3ba0c1c1858d94887b007c3b387650a8a1d842a589b71912178432b86210a1610f464343438bee19ba19dc53d0a9615142a7917507320e1c002829b072a0c7405b87610ec620c41248f39190a31a45cc84ef295e320a124c4a3094217ec02791890b624cdc27841dd847e08ac70441c58c664b420a6c0051c020c146d6410f8e9a077204bc73d25a5023e05b8005070e0e54047814d2952097403c824906760c7400f80051bde0e641c383950a9605dc0498dcb021e00bc04b8d5505360a2c5744097812e36840028def038a02846be8069261e397441f90ef1d560a34574433b82f2023a124c08f000a37bc19d8e3a829b023c0028def1c7608fc0a68e5d0686092419d8c2a84930924047414d800a37bc71d823f070e0e5428295c5029914160028def060e0c1475993651b410d0e2208e7a86770c142944249800a0e1c1ca92a0811f00146f78e3b047e0e1c1ca8265011e0c7c759830718560d0c0a6c0051bde20fc60a828d0516221a047c0051bde347c1328e3b047e39ec2de8067133e09244f68e5d011e36840a68eb702e614120a6c01f000a37bc01b87670eca18a42f085ff029a3aaa124c0051bde38ec11f8399071e38644fc8eb70e920cec31282491d5d27b600f81cf000a37bc71d87670eca0e1c3b0839526ca181418e8da10bc21bc437b83050c521ccc26b86a51d6d221e6aa90ef1d55179e00285eb0bce37f2228c451110d233e29e854b2611222e0028d07051a348a443c88b1d3120c60028887106237ca443c28d0516356241fc00507320e1c14d90ef10cd20c61478d408e77349c34a8d2288f3126439d828d08f2221c70e473b8a9614f427680051bbe22741578c988933152c29e84ed183231f444e847984560904685434b800a0e641c3829d0a9615142848d27082e0cd42278c7e866b00146fb828d1d7d09261638886816f0cd475c834b08f202dc69b80051c0a09247484335869611e472880051c0a02dc69b8387072a1cec19a8ed3063e1d4c1838ca9089e3a4219ac01f0e763b5405b8d371ca200147028245006e1d9c3b285f9066a17843118e91093238aa19ac73b1daa02dc69b8e51069611e40028e05039e38ac19a88cf140a0c1422d8db126ca39ca39dc01f069639440028e050ece1d941c383950c4207740eb874b001e1784769831f060e27b223cce510e6611e40ee873d1da90d2e748801f1062073c05b8e51000a38143b383990eca0e1c1ca834b1d72188c2f085f90bf617dcab98ed3107e3b2c14e8307051a319a1a5c831000a381405b8d370eca15141c78763072a152c1a5835104921ccc46c434b800a381405b8d3710620d2c39d824890630ca472880051c0a02dc69b82451c563a44936883106aa35720eec7650ec64ba205bc0b71c56007c0e780051c0a394411f8387071e10043b383990eca15143b1854b1d2207745038a130a1218a48b588d90696178412b87330eb217fc3028eb91d960a74739828d0bea31c41ac8c7494273a440ee8a07000a3814728823f108a) (q (ReplayFast.packedGroup 6 0x17c88883b52252014400f40218042005c069476d92fe068a3b5c1ff2302490a236c66b1b9909ee13d846c8eb71a3490e474580de1e6239dc71f0e32019239cc5990de51cb623583c70cd644940678a3d22911c563358dc68e0b1c3c36786170cfd1a5e13980c301e24f62207c3a5081e1d0233fc5930f29043e2b7858b0b664a3436e95d7021e4c0a32ec80b11ae4d0488b876e8c631e841e087828c57163c2b7879900de1e6a30bc6870d02019214bc293052e0e72308c6210d62019220fc7830a6e14fc3cc9129038900fe01f841e8c1f0f14a75950f22a21984032406f8c4a4544322806e8c1b1c44523460b8c3e4bba2fac8e511d2202c40c81a502974d040a586b88bc316242f045eb901223542f345e58ad24d242f2843e8bcf1ae44ea85e5815a19442f645e187be43f44708a350f1e037433c8a3e8b7b1aa43a4872c8a9f165c2388681096915163968f8b0e4d14ce3028786803f007c4cd452f803e525a295c01f2ad514a600f93508a0b007c99d4499803e44da24bc01f2a9111e600f954488ef007c71e4125803e0492231c01f2a3d114600f95208887007ca2d443d803e537221dc01f1f6510e600f94d4886b007ca6f4417803e46a220ac01f1b3d0dce00f942286df007c6f84355803e51ca1a5c01f26ad0d0e00f84968677007c9894337803e4d6a19ac01f1dc50bae00f8e8084d7007c733424d803e0baa124c01f1c35090e00f8e748417007c92241f1803e37b20efc01f1c3d077600f881e838b007c23140eb803e03aa0dcc01f244d053600f8714822b007c6924101803e505207ec01f22c502e600f940e816f007c9c64097803e482a047c01f23ed022e00f91ae80e3007c299406f803e4692032c01f0bc100be00f802e80c3164c3878794806f01340f8400b809e10aa000c00100c2002c037862b04524c2c03c92f88003007c03080370016073c037862b000a1d9c2a787650a8a14f42a58071000237ac307806501160bec04786290bc222842f1830b246622bc8e892b926e236d40ba8d06811f152c2a780050a8a14f46f580650eca1d842848ce30eaa181437b84d71f1214ba045c00b0002152c2a780050a8a14f46f5806500de01c403080370c560e1c1ca808b0df614246718ca72b861d52045c01f001600042a5854f000a151429e8deb00ca01bc0388037039e1d9c3b28e010c5217842f1843480cb001427c84ff0a0238044228db48003007c037800b00e2018401b81cf000a1d9c3b283870a8a1d8c1ca854b0bd6000430293650bc20c7430586290c621424458917d00ca30ac6558ca703be08540208c9d0e0636b2032c01f00de17ac0058071006e1d943b381cf00c2000430285e126ca18a4032808b09fe10d2045ce33060a3672032c14d1c99000600f806f0bd6002c0388061006e073c0fc862b000a1d9c3b283870a8a1d8c1ca854b063e000430085e10c1618a431885090eaa22bc6718c4519d232a48e88585042a023c95c8cb709fe0f644784001800a0e541c3831f00de17ac0058071006e18ac0328e3f1cfe3b043079233060e22c44578ca922fa47443aa81df257200046e7843b09f22112032c06f0bd6002c038803700ca023c185860f246622bc45a91d106aa4ae404581731b79022e1838d5d1baa05d46954065800a0e541c3831f006e0a344338c6680c300dc005806f016e01942f5807100c238bc72a82470c1e48cc45888af116a45f48e8835523864ae46ae8d991b8205d4689406180e2018471982430c1e17ac1b792330872343c4578d9502ea474423b40718eca15143b1854b0e66236438240618bd61d942a287630a961d1412380b900c201c41b78e87012e01142f587650ec2453c8be808b0112077c26b82fb0dee17fc1468e7e80e317ac3b285450ec2152c68b8d2b0bea48cc17d88b1229e45f40458d470112135c37b86770bfe1d2469185091a5e197427f8ce480c3091c0308070812f22c47618e8b0e922362038d25f01f90186123925f01721d142f587650ec217d491982fb1162453c04584d702f236ac37b85ff00c10196002854f0a8a14f42a58de71bd6183c0028de30e8a09341b784391a0e05e46c6403780de19fc0378465089a117c68b8e770c9a1792005c06f0016110c037862b000a002c1308101070e14f43b08763072a152c4ce89a1188e31240388c45012e0c7c2f3875518561bec18583ad006e22f435d86c509da20fc60c8115060e01946ef85850b020dcc8bc852a822b00146f1828d0d4638fc71b810f8922405a032c0050eb60c1c17f8cf91a0e377c308806506e61a6410588b10f160f6445388eb04d6214201bc5e7020200147238d2b1bfa388c01b8373116e2ec204bc06f0c56001400582610ec604046248395071e02dc0388c450e920d3c61783d90d6e1d8404b87b91876043c41f82e11831043e3b08c47074e1d8c62480b70a9e16c40878fff036e2f02087d10927ba1db45c78c3d0ca255c204bc76318921d84623806f016e0e1c3d88c430ab6025c217876b1832194443340978b02235446e88e111021e3c34b85a280e301bc3158005001609843b1810118921d8462380b70e661ce420a86b70f6a1ecc0df81b9171e2f04884912d18d9002e037862b016e0014080825d012e2b5c1c7839502ee0d34002862b04ba04042a2854b021e002c2858395009e0e3c1a687650a7a) (ReplayFast.packedGroup 6 0x280450d899313ca295c4b68a6b07520ba40bf8269215602d408d88091a7a2122147c02d003a04f4485875f07520a3c4c0898712ee25cc4a990ab05d209a49d8428f87521d7c0bf828f12ce276c5068a4d04d2203a147c17f07521d7c0e6828f139a28244ae8269215602d408d880921ae3cea147c17f07521d7c0e682e90516255c4eb9467023602d440494871e750a2e174817f07521d7c13488491012519c47640398d6e03441f183e107ce0f2c2ea85cd039e07341478039051627144d689bf135e26a44de858126f638e44ca428b851e177c06883e707c2175439483e305160b544f0428b87ca0f9c1f083e30d6e00e414582a90bd30b544f242a985520ffe16a89cc855316040e686ff05520d74724828285530b544e442838dfe0ea41ae93d305063fe2145ca85131628444ef828b13ed0a3e06883e307c20f9c1f287fb07fe19d414783ff0ca20f9c1f083e307ca0ec43e987f305521afc500858921c6239446b877113aa156c4ad81bf11390aa63e9817f0fe60ec415489fb0bd22a2a1ffc5df07ce0f842ea872907c60f9443c83b10fa61fcc32c817f006a0ffc4fd8a8b13c20ba42c488ac90f30b544f147f3942a1afc4f347d3931a1afc4ba45e993c209a43ae83cb071e0e3435f82e910a223ac5cb81e114e50ffe35f8a010dfe279a147ca8f150e27f44c88a1713c60a2e1d4817f0b1209a49e940d1800207440e980d107762232068c28b0ca2229c14789c10cae26cc4e083b912aa15a41da89ad070a07341ff80d10fa626fc22b89bd295e17a44db889b0ae23fcc0f084bb137215fc2d147d393820ed42e685df0e661fcc37883b5135a0ee44aa81cd07fe3b1c845901d02221f4a147c8a707fe0ee414580d1039a0a3c43c40d1803a00ac06848a783a2074c446c8a707390aa61548a8713fa1b0453342a9855227cc35e89fa8517017c145912885531afc3628a6285170ee41da839f0b9a177c1ff828b05521bc2145c8ed0552251c0e688fd111a4cac145901c8553251c22b81b5127a247447984c30551229e00e80250056060c0688008914307440e983b72afe55f41ce489d94fa27dc35f8a80911b250c4a386bf1215222e33583c52afd21de0e781d3248d12261e881cf03a6242c1ac890f10ce24d42c381a3027e0d341a983ed0df631b44a644578382115c4a3891710ee242c1d681cf03a607340de88ed05c20b8c16d88fd11f2240c775955910ae05dca1a922b0911221e1ac8eeb28c921de0db88f2908b202c46b85e6813b02740bd45e991ae202c1d6939328d914ae1e883d31325115e0de87ab036e115c48585db0baa173400e802d0bbe23b449c89250a5624742f4813d125a046c2098f948bd3176c2e68083251a0f1433845a7878a0a6a22bc90b0f56073c22b85a706fe020c4c381c112f20d644bb88671312145c4bd45a7838225e41ac836512ee25bc0e981cf069e0d340bb81cf039a09842d3874b273512261ac890e88af115c244890a8b4f1eac2b785db0b9a073c0e682610e961dfc49c8670891307040e781d3039a245c1ac8365121e17a447c4457921600b400e87ab06fe020c09e856f25961eac1bf80830bbe00b442284d50ade45441c687610bb6173400e81d1039a00ac2d385530912034c22b48458f5615bc1bf91510106073c0e0886710ee202487e884490ef21dc1ac895d28ce283243bc95f28ce28a2422c1cf10ce07041e585cd003a2114487835912be28c451485890236068c199893923123e445128413143d219e0b284f6908b1c3c33f87570a1e05dcaac860a907f164ca6d483183061d841e391289053264c8788a84903f1eec8a847fb937e1fce4d686bf13811e2e39192408aa30d64a8544998e3e19fa243c09303ca096a189c6eb26410a66106918a83332ddc5bd86ff166503ae2438af10cae2bea028c299286200041f18ed104e60ed41c986c703ba10040288321063a078c0cc80eb26d207344e192250aa226ac9f985bb0d1a489433c81830a8e0e4c2a68185076a0c4c24c8bcd187231746df8701102a318463287ad18c516ee2a3854d0a11126691285470a9a061424c8bbf0e0614245e3455180be1a7c75a44998cf2151c2a68d1d28f604fc2898551132e126461b455198b6126636b837286272e545c18b8d1a3a4b0409f851317250a6600083e304e60ed4894911106260a6424c44778766160c247429987c60ed4200805106260a64191877504e6384c2ff80012222127423b8ed103ba0334956866d0b9e563c9b08d8e88ef028414c83230bfe1dd413986450fe654c423b449d859606e41624499a1f207bc029801e8627000480783e3222209cc1da911f053607b4189849901e2502218dc66b0f650c4e1da827305360f8c00093230c06384c8948373243a01f4013405184e600041da83e300a23a14a18839c80a300041f18ed104e601440ee878b21f207bc0f1930107c609cc3c590f9076a0004189839d01d64da40f1831b24aa06140288ed103ba065424e85bb11f61a344d587fa893b09cc3c590f9076a0f8c0008313073a14fc40f8551093a07bc02881332311207e1f182730f1643e41da800106260e740c481952b191fee3fd8bc08f170004328805f201e0f8c0ca82730f161714334924b058a207c01088c290431fbc78a481f8f1617dc0bc8d8e8ff73124623947b171d1e2e1f180010ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c12012c01d0049249600e89c2923b00744f74917803a261200fc01d003d14be00e852e8a53007429446af803a1aba24bc01d092d11e600e8478824b00740924463803a118a228c01d08a1110e00e8442887b007421e443b803a10ea21cc01d087110d600e8434882f007420b485b803a216a20ac01d08290dce00e837286df00741b74355803a0d521a5c01d06950d0e00e83428677007419d4337803a0cda19ac01d06690bae00e82ea84d70074135420b803a082a0f8c01d03e121de00e8876838b00740e2414d803a053208ac01d0229040600e810081fb007407e40b9803a02e205bc01d016d022e00e808a80e300740384065803a0192017c01d005d040e94987828083137c02081028a8f0f0437a445d871a151c3cd4455a8061154869845d1e5921ae32b843e845f21ac8178ffb045e3c4a487c22d209508c683e902f04623fea485c3bd1f15240e1f7809c91fb079c6c348fb9a76015c27948f98992164429648f38f5a0eec20b48f18aee1e1a3cad38f27c61e52298c069013214c2476c77501c923ae17993e0820703fc081470b8e160bd41a848d989960602467c1d728d1231e0c1859309924a9c6b1400f8ea6003c3ac48c1878e566245ec3d30b0252ea45bc5930e1e1e7c1f88798916b046c20748a18b262282457c89911aa22ba458c81521fa235c44c88afa9ea1a842d14297800a0a5a3f7c44f0fdd22860b294d28c2300146bc45d98ad617620e9c1d30c21223e1f0918a911715ac98144e38782138a443c5772b95090e1c582428c1b1e9430640378bfa00da100c6631bd1071e0e3820090ef1d848f5485b8c523892418c3bf26e510561f4841490530fc499a47fb87264b1a21cc3ed08711d162fb91da8c5717dcaa345db878a4d9a19bc3ed066d090e1cc82428bab164c8ce827b0e7517362c9873b0f31169e2c9852b87760f9c157445785ea1ad2157c7a30e8a22ea141c79f01050746a3e8854839f1b741e3812d236213cc87782a8839b156c57141af87ce1e9c16640d1a48634ec0ff40258f4218aa00ec2830bb617540e781d103a6007406883b72afe194402f81cd035e027434783fd120600941578f81055a41520d7c1bb035d07360e881d30ec60f9c1ce41af928e07440e683b7053602b4abf86510bba23b2068c01d122e0b6c481409d8ec253a200ec01d122e0a0c00081ae803b0074141402b87e20e7200ec2e300560fdc00e894701a223b42ea85cd039e073422b890b051223e449e890f013a38e2144c3a5110d00ae0e881cd07860a6c067852b074200ac4859269051114ae0e881cd07860a6c067957f0bb617340e7866d106224940de81b307960fa41f8893d11e6243c4a685810a56341451188988a571feca1a4489991e28d21a7c567269106be1f188a0804b009401581af01f503662b1811b06ce103a016c89b1a09007600e802b005a036444580d2805b07440e6802d0b4e0362016c1d1039a0eec14d802c856b0e942b3818e8513074c0e683bd063902760e78867039e074c04e871107da0d3a04ec88f11da242c06883a50a5637741448993013a0fec9c98815091102764c98c0b0a5615741d281cd10aa215c42d90fd1016235c4408829034a43cc88785a3027e037408884bb01390a2648588ed111e14ac6ee8c0b0eba0e940be81cf03a2074c0e6959f0f1e1bec457885510ae43f440588d7272643cc35c910f2a7a275418180ad10920a241a7835310ee3f7c1bf813f05360ad48788bce915f37743c7855d074a0fec9c9889b0d36168a453c70f113b057c287488f839e074c42f45ab8d6e16aa446c563081d034606885d50b9a073c0e68e390c72168447c48798f4a0b3222bc3bd10f10346476894708ae21e41de80d090f3074c0e6880f863e1b2418e47fb90aa43f447085e88fe70e9c6f0876e8fa7215c0fb46f18ab616be1d383670b5e223a33ad3cb07f517a651a943f27b5177e2f088548bb3162c2d945ab8222575a1ffc5810f1d0f963d08d2c85a300040f042a98af616aa145c5c30e810a0e01680d9922e034617088fc80730ec4247402d83a60734068837f005a0c7401c80d107c60b4447c403982f25562016c0d107c60f8401683ff135d00b601c8769005a03441f183e107ce176c2ea85cd0bbe1a3c14187290de203642ed85cd0ed219bc14589a913c219642ec428b839e230437f82d5137d0a0e141817f007200b406883e307c20f9c1e584570516162415482d5135a26f41d68d750ab64782154c0d107c626a44ef89d3051f0ec432c84c318f50a2e5428a01051e2712141c0d107ca23ca01cc0d107ca23cc06883e307ce00e406cc5e9138900e6068858902fe0f841f385d50bbe073401c87291216243c4a1828311f900e601c80d107c206ec485890f01a20f2c4a388fd29f60a2c496403981a20f8c481402d805a251c06883e7129a03441f1890300720aa406883e307ca073c06c93db29c20abe15882af1ee5036601c890b0eba03441f0890f11ca05fc06883cb05d253c447e4039807200b406883e307c20f9c1f28975132625dc2c08973132625c42ed85d50b9a19bc34780d90cfa196475d42a987fa0342147c3b10eba286c4f282e9085e09a48eb40d985d20ec445640398072115c49e402d8d6e00e43d68d2d003a00ac068837f0f0615dc06c802d29f604f41f183e107ce0f941e588fd051e) (ReplayFast.packedGroup 6 0x24324d0c9a1135b25144d5c51d126d26a653b851d151126866b18f630c0a04b44d485271512268454649a99ac63d8c302812d148a29244d0c2a9118e569a4c5c8151b7d22be0dd898b1232160c3ae855b02fe101c204884d115d25c6204840702fe46dc1ef8970933f24dc28a892e918f1d84463812d055126761b0836714324ed44ff41398af61324375813909e1266e2bd8984932f29dc0d78a2e92bb13044ae499585c2271a4c9c7ad0f3e28ca4c8c3a703ed26361f991b4931706cc47a493f88fe24fa4c4c181099a0baa4c3c5730a55015e2cb8056930b165c2954983809e4e924c0c7a122b111fe0e0847f123125fe9a085691edd25ee0da898290a74bd431b447f88fe247a2d5c8d710164d042d5910888ff11fc42949778b16494a3efc2ed230d1f7623592a5099206240c384ef02c64df2277c0fd005e1094277472f8bc217aa23fc72f031611fc3ef8977098a15b43ee892f129204ec4a785e10a3e215449b8791062624324bbc5250fb91f7e4bb89390fbd25de1e885690ed21d743ee817f0e660fdc20484070f6a1f7c2f285eb06c20d9c426858705b625dc4bcc68d129925de4e789dd276a272a4bac6eb224925ce02a910692e324f44b7c50318d900fe2c680f9007d25b6000855292c31eac25b47dd836e25140de896111ea1cbc1e8817f0ada131449c87cb0f56253c4a485890ad21f724b0c96108fe260a4b3c4292aaa18143bf48019002053a4b0c1bd12c12576201840712b9259653d89f50fc629d24b0c85308ea11fa4afc75f0812101c2c291b7172d214e0db88f488ff214c493847f0e5d22fe42a879088ff252445f894f0ebe162423f48bf8f4222fa43ec38d070a009223fc56702fe1024203884b109a23a443e847f27b6253a437c3f10049214e43783a70806101c3ef896112ca36cc32b84bf10a51f7e3ef8657124d1f7e48f89270806101c25f87de92bb0e9c2b2865710a636ca4aac3610e6d11fe20184070d2a1a6c23f49479a9626ea49ec17f0812101c29a881b034524161d39434917f456416d890491071c8c287486f8ad215944b248378cae27523eec75d0812101c42593a311d21a543c747cb8b1e1e942d9472f837a23ba353c3b523f51a9617693f3029a4d320d8c26b03610c96a2586eb064908e683e8f2f0472412a326c3e9041a0b1c1c891868c5743f4470848889f70bb427d45f183c64a7226cc591200510c62038409106d0ae62629196855f0ecc63d42458cbe019211fcce30a4233b2116c22d240508ae31981e321f218ac3ee82770da601920fdc56f03f645443bf837f0782181439787d483f71244aaa415387a60e9c2ad83fb0e7a1d0c8f0959e80cf168c2c085831822148c603405787ce0eec2bb82ae807f13143794035a24a1ee2018c057007e1d3c4aa86330c42188c30f873300620b8c16f82d9006a40ac7c7902909be1a6c34a9023204e019c279864d175e3bbc1208fde80cf331464c802718f900d616c8035047e092c0a98efd00ce3b6a0a9c4ff048a55447c380671fd100d6829902d1f26415c34d869505b2092c11f84df208e00d477f81531fd500c602b874f12aa1884311861f00620b6411a823304563c447cb908521123fe426f869b0d2a41e401a8153927a2ebc16484f3193100c601f807300ae1d3c4aa86330c42188c30f85c50e66054c11a822b05b249cc437914f0062220c7868f0f1dba1a6c34a82b91e0e3c2c5d78f02806313fc122803121063fdc49e8c1b1eea369c7a64031a4e621bc8a780310f96135c26f84db23123e52018c03124ae07ea122c07500ee0b242878c9a83f701340278fee82a708cc4aa406789be0c24352405792aa015c1198153007e015c3a789550c66188c30f873300ce01cc11a822b1e1a3c3c44192730d361a54353895d10de3c1c78582fb117e2ebc2188f0280cf054c02b803f12aa18cc31086230c3e05d41a9894703f6019a0a9c057007e255431986210c46187c11982d9046a3c440ba82450a023f0202bc03f12aa18cc31086230c3e015c81682d904963bfc12281750a023efa02bc03f0e9e255431986210c46187c2e2873309b2015c16c806789fe091202bc06704963bf411f869b0d2a3b9c77a8ef900ae2ebc4af8f030be2054a26cd02b20520b6427f869b0d2a408c81382451dde090494a8fdf10de2ebc8a789d91e0509160ba804b0a1e3ea41648c9a80cf40a48299051048a3bec03384d909ae136c93d903492bf135c26d91891de109168148efb048a3f9a4aec057290100fe3118955007e257c4ae4869871244aa01fc74f12aa18cc31086230c3e1ccc4349021208240fc821823f0d4e1a6c34a8fe1207240f401b864d0c2a0bec818803f1e8d21a6119822b20d241ac8368ff10d361a54353803720c6419c17d864d0c2a416c7a5803f8be2136c2188869007d257e11a824b2041257678282331de5256eacb869518f5255e3d2893092ab18cc56b49538d2a565a4a3c633185e251c1718cb0929b163426292e6928f18cc617861f0c46251c01382d91921251e3198c2f05be31c24a1c64528ad0ab602481bd24210816156806b040924f612c954c926b18843a68636925b17fc479c64700c9007600e88f2855f0074157452b803a14aa2d3c01d0b4d173600e85cc8bab00742ea4617803a185a39dc01d0e7501be00e806e8c1f00743074705803a)) (q (ReplayFast.packedGroup 6 0x1a073c8571016215409c893f0aba05f42048405080e039c1bb84310f3e107c2bf8e8f1099107e003879f0be6036c1f987630e660034008893f02722974515946721e627d44b281110dbe20e41e085770646191420f81ef128d10c6003893f14d214544538a7686ef21540038139127e15740be8409080e1d74426857f114e24da073c85711ae202c42a80070b361d8c0c2800d027224fc2ae817d0812101c4dd840312921d748849341109a1adc088857f2b4a13cc515895d149e0604211842511b213341758617097100360da800791ea24fc2c181390aba05f42048407001a001c3ae83b30a6a212c40888dd2212238c497400d801a1d74003c007129100360068007127e160c09c855d02fa102420385351096206c46e837701ce1adc884843109f236fc4d48a190e221b843688434886304e40be8407081224fc2ae8583109623741bb80e70d6e442429a87db103600340038a7708620e941e883fb21e2267409f883f151110c6003813902fa101c204893f0aba160c42588dd06ee039c35b9109001a265c45f4377827205f449f85830aba101c20485351022001c088897f22c204cc4ff40e7827224fc2ae8583080e10240be85351036003400380e706ee0e941d583b3127a28bc4ff813f0b4a28646df8a770992164c28540e7827205f42038409127e15742c1884b11ba001c073865113aa10c452a900b148a132428d8a76886304e40be893f0aba160c218802c81cf04e449f855d0b06101c204817d0a6a20440c880ad2b4a10c444d85a30976212c46e8007231a039c4ea8d0514a9039e09c893f0aba160c203840902fa14d440881910862226c2d1847b124d0036003893f0b06004409c855d02fa10242038a910eba0ecc4bf8535109610c4088881111ba226c0c891090ee2168c05692850d6e238c32884bb14b249d4536400781ce11fc2648573000e00342c98013283613ec2a0867f093211722a0c06f0a1113ee2c9837f070a1e6ca0b85cc8027164c26485730ec21dfc8a886e706fe0e142e6864b0f350036003893f0022004c0068a8c8027004423f94fb010628cc1e28994800f001c2a0400d8a4e2922003c69307a2039c23f84fb0e6a001c87e8855293607dc450800c800f24fc2c181390aba1cd400385a30976039c2c983d108fe43c40d2813f01ba494c3c984b2801b15cc18989e8800f0f4423f84d701ce13e409c893f0aba004c00680071132226c45190fd10161f6c878818f293607dc400811c8e6b1e7c4a246938022264c3498a2d0f462a32349c0e708fe15cc49f85270a82169c51045418022253a27dc573002204e41d283ab09f61e8c1898a0289f715cc18989ea84e309c43fa447f81ce067409c818b08fe070c27d81af139113ee008893f14da148452442b78dbe13ea073c93f133e0adc073893f14ea146c52142b7927e160c00881390aba05f42048407056e14d4408840314f6146c52444038dba15cc09c893f0aba1e7c141928d06fe0e7c0c7811109e613c430085410f321e6c32281c4856f24fc15b851b00222924202879f1d1d0ade36e8011080629ec3cf8283251a39c41c0837f0c02468c1a140e7935624fa008c139127e15740be80130022003420484070ebe1604a0989c711ca205448c8693121a1cd44bd93db12e20f7c51a944d18da04fc37d897d14ea4374507814f07c2138c1a8880513ea0b9c3fb83ab10a20adc073497d8812101c49f8139282623944bd8c6d0df62054a26813f27b616042ae889b0b4628d406e8679135d25ee48c81b511e91cd648c8735036a25ea39ac693127e160409c855d0812101ca09889b0b4612ec3af817d1096237440a88e527b628d4a268c6d0cf2037409f86fb135a25c44d4873514e925ee349893f131e149c4be47358e6a44224afd3db146a5134636867913951a4e349890d921a24fa349c919127e160409c855d0812101ca09889b0b4612ec3af817d109623744e3881129f6257c0c78191022202b44a491090ee24a1435b86512b4a1a4c8c6897a8d2704e40be8407081224fc2ae85810ebe212c46e895f123253ec4a487712826226c2d188e50d264f6a4afc91929f604e449f855d0812101c0be8581282623941bb839f07560ecc3c689ff0df62254372934f1432257c8018a769397037409f86fb1359246648c893f0b0204e42ae8409080e504c44d85a311ca0f4c34d878e939324fc49785231289271e09c893f0aba05f420484070ebe160429a49478272251c52749c58e261c2403249c3899253da4bfc13902fa1024203897e93830e940a485870ed921de2678e6288bb1d8c3cd845d06fe21dc2a9864722a126fe174835d29c526f633387869377057c41f49b98846109430b898925f926de39a876e8fbb15c43ee4139827224fa4d9c093057e024401748ef8e1e143a09cc13911dd26be25d89ad8a86362a4d0c1b50f7104e609c890d925e148448f48af82c6032c382c1730551032e06280cb005d041e2fc85f7118103562cb857b0ec2060c3cf84631a5a4f1c321860f0d9e1b6c49687050aa61354014801b020e03541544139915e04e40e7894891e70f1c8d887610aea060c26484d911f24a94a0d870911e504e64578139117f2a242938a448273251445789ad02721d844d081830a4e06ec0d988f502fe22fc0f08a36917f16043af8409080e15644268919117e) (q (ReplayFast.packedGroup 6 0x1c6038809f80ae06d4561405789462dbc02b809f01ce0c4423687a316820ddc585871516b61564260947f2a55128e0de831086ef039c188809f0af6165c295813886230c445a0805701ce0f1404f837710de10c616d8b0a883f190c3074377a5ca0c4602b809f07ce039c3d194d881cf039c2c18b6f062206f4553431181ce160c5b78b7300ae027c1bb8b4106220b6c42b8b0b05c645643468add0f4a52fc5b8894116610dde073858308610c461d9831081cf2dcc0738b6f037a015c04f8aa703822d041e882db1616107c1d9881521fa202c46b885526821ae488489d507f60c24056865126462c7a188c80b11ae36cc2f38b5a81cf2dcc02b809f0ec6039c58583f104e60ddc553818307860e7417381bb16820e9c2478b5b019e38c48738111025a2c7c5b28d3f0d8a236c41e933d06210dde02b8b7301ce2c2c04f855b06ee2d041e888b1083f51fc0d2437781ce2c2c2ad8057076e44bc20f40e782720ddc073448580d2037c1d4437787660f6c2ad8057050224cc2478b5b06ee11ac328847f21fa06940d180e101be0ea420fc89b083e168a1d4c80b11ae0ea2236c09f0812015c236809e88ff0ecc2ad88091132235435c85a3221202b425d88e3231a2d921bbc00707b617744ea88d511ba43f43ec81a503464d0403480df06ed11b616d88711681015e02b80708813456458541bf90aa23541fd87432a79015e02b809f1336015c0df8b6f0b062bd4201c40316e5015e02b807189722d0202bc409154e2bd404f807116de160c202805716b5102657a840908bb0b845a04409954e2bd45b9809f08122bd45b9857d16b6027c2c18b6f0ada121426286810cb2177405694ff0bd9102616a8b0b08062dbc3d491588807107c19543b98af619ac892846b0e5a033c71884eb09450ea600383b30ad24d040c88db306ef03fc01d933886730f7c3af817f21fa238419c884884e30ed4093c2ed18ca003204fc09f161609c404f8b0b024e04e616d8b40824f04e458f809f16162dd43158899101216241ef817f024e2dcc9ef867d11ca23a468e8819027e28d415580e7076e2dd43af946707562d943e494fb05ce0ba459883e124260d441a687af0c521c9c5b786a91a0a44945ad412782722c7c04f8b0b16ea18ac46a83df0ebe05fc69f83ad16ca0b649ef867d1b662b7447288e91a3a2d6c40c813f146a037415587c905ce0ba4a4f8b31154e0f8409b80cf1c620d340938213005e025c9ec4139813e2c2c09c827185aa2bd209cc09f16162dd431588990b1204e416c82db15ba2d040f1827116e207045b78d050a460dda138c6df0f5a579209cc09f16162dd45b982d927be0b6c56e88e51682078c77580e783762a9a04fcb75013e04e458f80e715ea0ea417082df1682102456e40e782722c7c13884fb08da039a09cc2710272117457a413984e201445a082e302722b7204fcb7504e22dcc04f8af50762100c58f82e105be2d0456e83b907c64fa4598939526862dc446a880d085e1ec45b7445d85c206ec5a0440384e216240dd8b4105ba2b742018b710a5e1f7c598440383762d041df83b10fbe2cc47ff8785037a04ac5ad8b6f244615e4764953d03361adc00f8d60813f2dcc5ba827108062c7c1d6845d168211fc04f83591661117613983e3223623546d98b5b08ba06fc2ad8b6e88ff09cc1ef83e92986446c56e885506ca0fea201c58900a22d042018b710a5e2cc4a61847e8a5f0e9c87190f703ed100e0288b41074e09c413993630786060c1058b311ffe06f40958b6f1efa156ca9e87710d6e19446b0801f224d09c62018b41097209c458f840309f72d0404f82e306b22b74a618b3084e3100c5a0827109730b8457a427188062d04553827108ff0b8c56e440987c64fa40fa840888072a9c2018b7307760f8c20087af0f5a2dbc203c40716e111ee2b4880911aa21844ea4403886251ec57a82a71266100a236c3e30b1209cc236911b16b62264682445d87c609cc6e6911b0ca24fe2218c1c116dd107e2618b4e88132dc49ca8b30880f149c5a744058d9a3412201c0070aba0ebc217865911aa23742ee90fd0fb202c4a268a35031e03fc298437796b625d45b24271877a09cca6181e3223e2cc46c380ad0ca217745b9866b16b607740288b4083bb159c1ef834f289e560204fc2a707a20b8c1708add15ea530c1398b31013e2c7c0f1911f015a07741de8d87154e19441a7843f16b619ac5b941dd85c22bd41718add054e530c598809f163e04e61e181e31b0e09cc9b1911f02560c8c18e838905de0bc42ff90fb0372077204fc5890ebe0f440bf83a105d250dca1a876d0cf621540a290fd109228d404f827081cf06fc5b74011800e1afc03491231d8e237407f81170fb2053c35c93071005003640a88e518da513437d813f11a5001e49f80070a4e247a003c9450022253c00388a7001a267c49f400d800e26ec09c83771292039c003800d0f3e0a0c681852f11260e7c5058a27299627c21bbc93f06ee15fc49b437786ee226c405840312910dde682893e827304e449f855d02fa1024203875d07660ddc2028927126e15fc42688091132235435c92850b451016003800d127e10142bf8a2b28820b6c4ee440582720ecc3ae893f0aba05f42048407109a25fc404889911aa044435c85a322121dc405684bb0d6e194493a43779376) (ReplayFast.packedGroup 6 0x160c24541ab830615e4067846b03551c160b181590ee21c1241fc6b1053d171e33085c7118107be0f790f88fe720fc601422f8d6e1fca055c0ab045e23cc48f484f96fe149c5ab422f845e264a25ec2d7162508be055822f026e13242bd876103064a94239881b2b5d08be25e822f036655e44bd87bf11e905ae2bd871302d6183a357c2f90ba2230a25ec22f167a15642c0859d03662aec1ef8d050982467c44c88cb0df643f433c8a35289a037409f9502815708bc0558b570d5e14845b640ab92e2247c11780ab03661abcab1898f28f2213c4be897f074e16047ff87e70b4612f45a68d3f16311f9e1e988991f6a228a055c58112e208bcab1859d168e2cec58b8b3d075a12f42d1889b11ae254c3b784c90d6e1f9c4b88581045e558c59e8b3b097a168c44d88d70156254a4b8c91f27d625c44c9cb6d0a422d5a4b8c91f27d6263c48f822f27d625c42c083a7091e25f24c7cb6b0a422d524bfcb2f0a422caa4becb590a422d2a4bdcabd0a422b024b8c91f27d625ae59f89658a422cea427cac11572213c55b495d958234fc55b4953967e2d1c69f8b16929f14e4992494596fa1b14591464f8c9e019248fc22f2a6e1abe48f8d628cc72b042918ac684c30e446cb422f8772033c1178e310b3a06cc094811f09b205cc0bc850f010218a413094790e12138435787b90cc51abe1e191268cc718a438484e121ce38c49e680cf0af20f0c0c183f5201a01940eb8d090eb11386334866300c913664a2802e893f156c2ab8b6a845f0ee411742618b6a54da117c59d1c6205cc06e8001036616d40bc850f0df654dc3dc822f24f602fc5ab8d85157908bea3c8e3102e6143c24f84e521ce38c40b9850f28f24f34389817901ba15e41e18183093e08bc1fa82610b2211ac80686350d5d127e13980cf07860a6a117c22f0a1e2ac492c8ae484a3094411c41b18dbe44920d5c49f09c212820b5c7090e9224fa055c13709b202ac486416787de06c2080c4cf0a1902ae1e1818302ce05ac0d581a90202042404b80c3015525263568754928f1c243584945812e11ba1a3c273068d21d6ad7952710ea494249fc6b1118124f6389850e926f133c35a434787860d1a499d5272b5d24a687e88e1289a31b409f86fb0a1d21c6139911f12524d8c438492f82ca4c9a494c1e301224fea493cd630b6a247e09b93911ec524661d094ca921b1324ad7481b82c6206a47ac5910b021674acb952b0b46226433c80dd1a421524a77477181861dc2471c6670de922fe179809c912f1644ad7923b0a1121c6061802e90c71eec696486184e60a6a427c3590d8a1fca426c4c90ae2218a41fc6c50d7a2fba40dc159005d203e1e1896a8e0f03fc0a781170e0d20164d293810645200e0f1911f053e1dd473548018c3e098a082c57b02091fde10694c48feb48c47d647d1829a1d4a3d8c21b04911ebe1e280828f0b543c0e2473f8e7e12023b9c1c52b9d01c62cb83f3030a1d840388181019a031c266843b06751dc6064802e8e5b0cd416546f98af604ac36f95d52b0e0aa2082c73507e20f1c0c18761280a1e7c3968d2d278e1b3c36d85b906de092437c810505f2566c154472d878e1e7c6969261082e1b3c39647358f3e543c30794eb0e5b0dbc38695ce8e4f053c383d23d0029107e3cf841e8da3185c25746cd8e0e0dba358c6670cc201922e1c5c312811a9646781c48d270d2435894388cff0eac0c8467b8b924baa0cbc753001e065c3ac464b884a13ca315c9b3284117d60ae89290e224fba2f3c4f30ec6166c46c89b88bb705cc19d45cd8cd21bba2a2c76308d649042cb93d10aa515062ad85a3229a1e1229ac3bd030a0bb40ae83eb295a403424b86a484a30944a2145318c2e37e2295c765231d13ee0f190f8800f001c29844eb800e17d20a5c0070295071e00381c6802b001c00a44b9800e1f42251c007109d11fe2f693a522e511b62b086c50ee511762f691732abe4e92218c7a522b110267098544880f0eb4247440385da319215ec20d05790dde17a8296857b0af406e8eac868702b41544311878a009209cc5970621027e3cf950f062101c62bb912508d619ac2a986ab22da465430291890036135202bc057158601c404f813916810c463cc8707068504e6170837680e301c402b8ac316ea160409c42a5877a078c176880e827306dc5b7407180e22dbc02b81b71585039e25b82a5224901c6038805703662b0a038c0e700e204e43d18b4100ae2b0c188837795ea392c218431181ce01c409c87a308b904e65ba958b154e015c561813916b6101468284c106222bd209cc05715861664073876100e216740c2857708d604e457a9125013e2d04152810b062e10c209cc09f08b9039e073840315ea015c5618e4b161604e407380710f4e101a073c0710b3a015c4d08ac280e32a9c02b8ac3030a01c40738b73078a12dc5ad837716ea0fcc06d85db112e15cc5b28d051136202ca338b1f26aa0d2c30b87810d620a5c18f437780e2039c5b984b716b6562c02b8ac31a0a1304188c89911c235d4585827307de03e40da8b4122e2565a073c0e716ea102404f813881cf2a9c1d980e7091e2d6a073caa700e2562c02b8ac301ce2c2c04f8b4107a6166407c82af09764ac433c88bd0f1e2c7c87f88e4855f254c15740e7954e0f7447288e111ae11ac4ea865108fd)))) (q (q (ReplayFast.packedGroup 6 0x1a3a320d1b924420a6a255c2771d110806013820104e6164425594c90f66492441444ab84e61904a68821113960cd20b7c591095605ba107d21d0086189c41a805104e616443ad846b0fba1ecc15185772992249c10784d886771ac41a49459129e1e1a17bc1bb076e014413983e3067616442a984ab004e0bdc908801b2a1a142217bc0f701e2164402883e304e60edc14d86af066a273440d82f70422560a4f5c21b13d51abe00d81e50d5d251e13983b7128d27fe3288c2093fb1b04602454d8ec227f21a2c5910a1e142c49983450c5215349a949fd8ae64a924fdc21f02ca220a4fcc5590aae33aa4fbc6b1054127d62fb947693e7164c92449f1836a4b524f7c33b2b5d27b635889eb8e4a0d4a4f4c4e1139d0bd697892210cd60bd43d949e78046275c91091b90ba2447ca884729899e1ca244ec59101f646e4054889c85eb16449248d730d020e4417a8499087127960f189a5223d01de03b937c93c722843d9876113c316443ee40c7819a031c40d817b01fa4df428780810b2618a4a4789d893bf005c0f289d704ca188c12d49dda5ea26b2475c165012623aa109c1690425276e000846b0b2205940bd88830f6615dc3358927294a136409e81e31ad1115e267845684270d4c1a882f304261362402c1e310090b362c983fd076e09941318d8f03ce231407a82170b760b32475c09111d5276689287b293af45a44d648eb82f223ac26c49c58b2212cc25892c508e2271222bc71d08ad274e3a286450cda1e8c34749ad84c626b412d49cf812e24724e2c625241124de1db829f053619a41c880f5126e185c4d349a189a2025c19d4947a28e268414e42cd859a144a487d50f0c1e14ec48786cf0ef6193a2f8c7570be21d5c3ac80e30c0e4a7241ac76509c220d2487c781128e1d4a123c251048d110e4e284430ea51e4e3ab87930eb1137648784db09ba05e47d2490fa13e05e426f8f9c84a31c4c0eb863a848f1d4c98685f90a9218ec11ec61f25d908ee2a682cc846308c4487823b048e3fb211cc23904a23c4c11e902e921f243c80a49cd84e60edc9c2914693970bdc03249c9836a00d24cec5c51fe9266e2c886f2929348b498040d384a605640bd402984e6227c02183e300a200043d683b7131a00a431a91991292361a014d4ab241e034c1ce80290d5a52e24c6c3e304e60edc8a38499129317043364911853e0a6c2708391126d089e0da955f00460edc6c7826504c604f403e82bb02f6268c1fe82270739209e0c3882691eb078c735911e913b0cec2a94875a43e143a113c165044e2522071d28f01c51e4e30389c48d0f505c347423384663c022e6d22100f6143a24cc2a10c060a6a24bd1c528e10cee2a594cd07390b3626794cd201a0192103c74d0c46544c28741ef968a2a7c5948b3f137e2c5a077c46508b23c5a055c687093100d64ce803501de334201ac497006901861d98206806b0cec07780ab0f2612dc54f8b03167e2d1c1d980351692081c1ee4035806a4cfc19d82cd03de0182296c4c1065d0d2e2db834b0a7214dc29644978156125a0b3c59502be059a19dc0ab0676125e2ce91be840f081c47243138ae60c4a19dc33b01de2c0c055958b006a16742e68b490f720cbc0d888f48677167405580350f76070c4c694070f7a125c19d416f924e0cd20b4c16f02d213620f7c38b0c86185c27081ee86971ac441c40ef815616740e1911901dd0bae37181d70eb103be2ce80ab133654dc077859d015600d40e1834b113a057c98f85952b164cfc389850b12220bac43a489d8b3a02ac44e81c2938f2b842918ada81df167405581c3006a0d2c4cd85cd01dd0d2e4ce89c68677057c98f833b03da3b344d286e906961dd4720873b1bf1271ea9b859d0156070c88c879290eb21d44ddc2db16251e4e2ce80ab0b9a562c4bf45cd914e070a07ac793137503be4c680ef01ea0ef498f8497005e07b40668ecd063a366c178866b0b9926f62bb85289377080439d49b986de17524d9c72306a526be1e28539099e1e0c4719150935b17f431b490384e6240a4d5cb450a4e2cea4d4d4af19cd26860299210928b47b44a2495392a62db24cfc04f24b500d601a899d815616744cdc1c3132f16440af937c928b25145b4499595422d34a338b18806b00d4a9b4953955e2c9ca578b808be70e9c1d28aac806b02ac2ce81c3006a02acac585f32232254c25b897e92a702ac4c984c30156264c88c80350be6562c4a940358b3a02ac01a81c293272a845a68b1911df52bc5aa403582be167405580352232562c477897f8f7e25f621389538a422db41978b08884f2c141978b568547033423583c50cd644942bb9149240a109c15186f5072e4712488c53909c20334488916d28d6254a4b8d27b053d244648891b492a70804213806492230dfc4884927830e478a01ac50f0e1e1d2401a46db878a1b6c4de491f95262adc56094af1591136626c80c7005d02ae49380aa8ee30b6c55a449f84ee0a82015c76304e600aa0d5c3d12b8d04a61e1802f0ee204a40cd40abaa6e02ac38781b30b2616749f880d5093e247c0d5933f0256439c7be87bf0c2e1e74259838907960374407848b2a5d247e2638e3102e6143a0d5c0ab0b261d8c48f81ab1c61247e05580d50366263c3df849f12f625f42c185a31136235c4a9865729e923d62608b3c8917) (q (ReplayFast.packedGroup 6 0x1a2c3429537099215cc04584ed09e2405c3c340298ec206ec1f18273128e19443bc805f05ee0272013c591006a06ec03d802300a206d41f18273076e1eb401b84c911f200a44a38651004e017c1ce853d249d009e07b80f101fa251c0288027296e48443569588804f01441f18273076e126414d866d0bae1a1417c802701a638a2014c7ad07c609cc4c680210052502201bd5b507c609cc4a9891f006e3414551947b16c101ee01a81af004601442ce807b041e06bc1f183b70d1a080203dc035004606ec0288273076e4ecc346924128c2251c01387190ca2017c01582f9091a0424a5b94b3053501de02f89ff286100de44c889b2236235c4ae8ac8804701ec0118591006e087c0b2937c806f00dc03d802300ee031c2c880010fba05a203bc0370b2200d4074807b099206ecac5802311f24c3446784430ece11c43ee859d032e1efc2638ea5084e4654452403781d2008c01a83b707fa00dc0d4821e806f01ec2c8859d01d201dc3d987610fba00d40dd81b50992562c3df8037112e213a03bc07b006a1eb42c88023000201dc3a69002818f03a401a81bb2b16008c06341698b3a18fc3df84c721a608dc82440e9806a06bc03d8593130e008c4fd87630c7e01de01a81bb036a1f7407485a11dee013403b809481d32ac454a8ad908ee2b8a03dc02301d201ec0b48035076e087c1f081a982ca087c1a282230a1d01ee03d953681f703ec81782351e2503ee125823280f7008c01a81bb01d2081c03d958b12fe03ec0f381a881f7008c11c897d0976091a03dc0fb096e01ea103c03503c306bca9b40e9804603a410f94792a6d03a6074953680f72b3c571807b15c903a601a81af0f5a06ecac5802301d225fc0f081e7897625f20f0c46b035e16440d48ef7129212ba0d4c9f1133505a62c991b30f2903ee5678ad915ca03d62ac852c81d30734063cad7159e2b9403ec4c3065d01ee56d8a9500c20f72011c07b01ba008c01a81b503765364ac5838d071e0f2c1f380c700fa54da047c4c3157901f601a8023037606d4a6c83e707960e3c1c6838b2b1601ec06e83b7011e01f4063c1e10f7e122c01b408f896e4de4150829b0cc21e4c3198645121d01f601a8023037606d4a6c83e70796562c03d80dd076e484c2f8863312fe01f499f84e1045501f6ac580fa80f700d41db802300f60004200838907165344357803500460edc20083e707960e340dd84b70b2203d497e81e301d24eaa03dc59d098e01ec0bb927680f700d41db80230b3a10041c683e7098e1644944911524a248b49328687282e023c4004037956a0cbc5654023806e008c01a83b70b3a031c0b481b500f601d417a407b836a05a41db807b00fa0bd20b4c3b707c205a4433807d042a4bc4910864109c250c41bb41698e2e06a494383530e160e44179807d042a53444f440fb9326247c261848a818f00dc0638075006a0edc1fe8177036a46e49109431223e27ba063c001006e008c01a83b70b3a0ff406389df00f601f427289d712b2188c4f38d8f0b2a06a44d0851280f70ff4000807b04b6098c4d687b303c6188489285bb2919031e01a83fd000200dc1db80c700fa139410385bb04ca363c0f289a10a1214dc2ca889c818f00d43d681af000200dc06e802304b6078c0dd958b036a16443ee899312a6247c26183df091500de01180350b3a00dc06388eb076e0f8410a80fb0e2e278c0dd89da81f7084c06681e504ca4d8448840c7806e008c0639297280103d6ac585910de650040f084bb0cf2232c4a940c7806e008c2ce80c701ea081c311936113b103d601b802304ca363c0f3803507fa0edc2c892fd0c4e45a411d807f0a15031e01a83fd006e008c2ce81af0b26381c46282cd042e18dc4fa80c72a6d00de011803711d6096c13181e703ca24d40b4835281532b249ef8b8080f7164c03d40378b22008c01a83b707fa03ec01b92fd0c4a460a01bc59d006a008c1db83fd01f602a40f1804d03ce11ac2c88001047600dc0da81bb0fba02440bb817909b2268c28694f30df615dcac5899312a6247c1ef84c3115500de1db83fd01f602a40f1803703ce164407a89a70d0205dc3ad40a98b22097411383b726c2449412987b30e9a244406680910151094e9b083b7035e24dc31b80cd0cd24c5435740fb8b22098c07d82278c3e4bf207dc26304b6079c49a81e30b2208ec28440a99ade136203dc263035e2772011c9c90e5200d41db802307c21674000807b042a01f415d92f1244219044d184990a560d240dc86b104a609544d387b328ea06ec113407b8e5200d41db802307c227242ce807b00ea47bc0bb8fe32442126427b87250e4602a43d940e989564d7a03dc02304b6098c0f3807a815302a438e80650d62127a054d4c5227627da03dc9351fc5008e4e48035076e1ca4011807b00fa0aec97892210c8245a44d1911f0ba20be41fe829680f701ec01a8729139201d41db864101f602a497889a30b22167426385cd246a573407487ad0a9a54da03dc25b00f6098a2e6c3b725e2274c91a407b83c6079c4e487290b22557c01a83b7126a1734a18850f0a120ff403d89a090eb01e40bb8874929f4604680829c9053041c31b475b84ba3dac0f3823b0e761432394c59d098e2712127c4c116c50906127824120291abe0bb817901224f8426c468f8e52143a322c6450c3e) (ReplayFast.packedGroup 6 0xf743ff87d10e822c0a3eec51503cd1d060f38515161204cc44a86e508161d0458085830ab622c46df47d197b60e9c1de87dd17be04cc372934f08162f645de83cd1af6518c32b87d110ad1f76011851517c11f465ee90eb21ce2e1a3cbc12f02f51e565d292c117391e4e1ee91910ffe1e0437c8b108f0b37d40ff90ef28951e06587852716091dce1ee9190829701a40a5818e8edb0594392c7250a1d0f761ee8675036a2c0a3a8c57705310f761ee8675036a2c5a359c6b305f10f760da867507ba1d4402b876d0ee61ca23bcc89302660ef440247738266061437285e70ed51db63a880570eb7145459f4751804606d43ff474d83d655923a0c71104711cd6ab487298a3a146c66543dd8cea0f740da8b450a3a1c9e0f387fe87bb06d433a8b490ffe160439383dd11d2220439481b11a0a2cf2394c023077a16743dc8b470d02018459f4727836a06cc54f4345955a2a5c1a283dc8e1b2ab42178a968d9f1304626468788464ef233ac2db0d0e2c3c33a86c980461b0e28e80568d8315dc33586448d6b156c2ae8ba68d5f0b8457e46ad8aba15645db45318e9214c2343c6870d4f0b6c57f46878cea079c16d82e3159e078c28a924316111a1616d8b108d031b94a82934f0eb21d4c178945e8ceb0fdc3ff44ef8ae213ba00dc6511e79005e00d801702e1127e1e4839c81df19d4077849e8ceb114c22f84611e3112be794844d1e3d0a5e1e286eb28960c7c328805f052d12262b984ae85e7239440a848882470bcc09193888cbb158c45a463985da55cc31c929f0c42223a325c17f0b124f4a2e1c3630b8519161e095d5103d190e3cf926105061b74946838106fe468c32f81c500ca1e5c30f87508bab04640034417882e197c33289b90e76173e36b8876882f15dcad08dc9137a1ba434485d484f70fc43cf92610b9e105c1c0864306de09ec03246438f3e1b3c8d145cf8b9e1a243b943378f0645442ff833684eb35a413a841e83a307441fd4641908e0052312c77527ad0d260bf83488be34664ace433f85660cfa1a4c3a507a61d7c3a088570fda0d222e8c6df0fa10d262c483a50ace0f4c3a09349024a103c42a80b301fe43f400381a4867b1e7c19e409f8f3e027a187c3ab20fe1b0418742778ae61e1c1a4827723e517361ac94c084730fb48c5934d04721e722e1c62f26ed107e090812f005d03563cf80d486830b9c1a0434b8ae60eac1e291610322044405684f10eea449a10bc79f10721b7c33082170ea50cf61f887350a6e4f943cc8683042d0996264826484df0ecc362946722624f720e3c3b30eba0ba408986bb06121b0c3e4833d04de071a11ad33f0695027ea8783c50c86027c20f83890b86469c11a87808b8714e433086b10ef6085c35a45bb86461dd46cd41cb86c2089a0e4c1c9039621220f6c1ed005d16de33e8872804b0f0401245a18e1a38a221ac711086905460a88dbe89f7182427d4595876619722a8c1e3223e23d436489a489cb4af4272454d86d61cda296c7030aa1144ea638790831b200c0c6880481ab0f1c04180d48a1b0d6411344f78ace5602272d44d146a31b407f80e10dfe1c9a26cc6ff0b8512de285850f099e4854a0c44af878a1e1ca25945889570f1433385f90f0d127e84c845b1e5112661e2866711f9123613983e9117d122e417882088ef36fc02b414b81fe052a221c6bf06ce05a221cc183078600aa213c7a527e90d1e0d4834706690ff63878956871f51340218a3486ef04fc4bb43498daa1b9c21c4345a25a10ba19dc279005d054640c88e902a100d600c8017019200d219cc1e315610c9633387750cc210f48ab843885ef1e9c90942f584f2091a166c39107060c8215dcaed1a962a7a151cb9717e50a1623d83a71ffe0ce414289d4837f082c1cd810882a70e9c1e98153037e215c47088d7136e567a14cc7ad0b6d004689188d521fa51340088a3484cb15cca0d801284c70e8c1d08ae884c30e9c24742538c021814aed4251a3f20192123c3e923f508ee33c92a88327064c20895928473189c75e42378dbe1d4a11ac6cf00c908ce55780b515f908ae26489ae844f0f5c4e0422387820c9210fc2510c7d085e3cf878484270ef4130420f87d21fda098c1310c95027e2cb809e82b30564457420787c21a9a100c76511b1043e3d5810e83cf008c02b41a984e6227a0b7c3e9053105a61d28674824b0f443b64109877a2492074c74318a1034e1e783d307a22f92063c3cf07a62c4a045c02315e101ee472881512bd010e07f8006806f2d8c33e8b06806b04941544027a5ea20a2011c035076e008c1f18027080100a637f8a9c804f00d4011802702ca27ac01b883500a209cc2ce85910f161f7401487b3041e15dca6482a302de52fa014c037006a008c013816513d620d42c887dd0f1606ecac58051036a1eb40144037804e00d401183e3076e09cc03b852b00f605944f581bb0b3a164401b87b30d62251c0118273113e00d4021876102ca27ac02883e3076e14ac19d403780f600d401180270376059402881b50f5a1c5c929803680f7008c3c58027804e01ec01a802300a209cc1db859d0b2211ac04587b30636083c3b08577299203dc493891c8117164401a80270376562c03d802300a206d43d680010fba00a64a9891f1326130c4894027806a01ec01183b70b3a009c3d98029243a))) (q (ReplayFast.packedGroup 6 0x167400c805d01da04841f180da835b33cc60085150a3a4b0465d41718c7e12ec22a8ad682bf18f446141218242167400c805d01da070c3db812b02f6005c0b1815f01f6230c2e286270c4609040f980531d92066c2638f0882bf006409080ed2b7a057a0b3c8c30c4609020afcad315aa2b84572852f15c5042e02e8017802e50a41c482ef021504862ce801900ba04841f4859d01da036a090c2ed0b3a006402e80ed03861edc0958d61285a05ec9f994290dde05947648e4501d63ccc840824b2a5103ce17687cd00da107a076c0190b3a03cc090945107e2070c09582a90af620c41c882f101d90486079859d003201741f8870d02be0484097817322b21a349208479228a0cec1648391043a24cc70785bd1cbd057e38680f30b3a006402e83f102f61a34920916b103e0b1c1c8839727e650a413f80168217005c0b894292a6201fc95f40f38b3a006417687cd00ba1d8c036841f27e6468492089a303bd03b68f386890d060dbc05c95430a51036e3d9840080db062417a405d877e360a00cc05d003203e403685f507de112c0ad817306460b34a04922305960b143418255038a1d52036c6d301b501760d9801900ba06d42ce80f922b5017600c80ed07820174085806d089605540ad817301e6057c6fc86890d0602e43fb832305e221320afc44b02e60f04707943d02be059c10187810171059e0ad815507de061421d885b04f210220afc3c10b360fbc97a81d30fed03ce22583c107de1d3437486d706de1f72076c1b50e1a0062036c0ed01e6107caa5405d85da05743e6844b2a9603b420f401983663aa400c80d700da0c5c926943302ee10ec101805d02be1b943e2415f80da0c5c00c80d7286610ec10180f90b3a1704944410b82be1e5c0b3406da49a01b4166941080db03e42ce801900da1b8c3698373251101b600c80d7062e4464926943302ee10ec036832311f620a2036c1b52232015c2bf872b062e056c92680f9035a16743db80d707de0a9c41488250216269416788c30c4612cc25d81cd0a3601b2085d1191052209407c9527260a5582036c06d1166438427f90c2803306b40da83ef030a167400c80f9062e49343dc810b244613bc1b986d3251e0c8c16682030c220b12085c31708d6493488c859901f20fbc0c280d128220e441c18399134a0b349f9831502161a2c982401980324464926872b09de170419181eb06e6483441445c1a232209441444ef8b3203e497e4167a63e059a00cc3ef003203e418b815502b650441c1874c803306b41f780f9062e4464926815502b6170419d940900320e441c189a50d8e34ec8b684ef105107360e688010b4506b63b083c1035a0bb40ae87cd1b8648ac13c821b083e1fda0d6c1ad0dbe20bc1018317249a10ec2889223003e50ca417c1ad0dbe0f041f780f9062e05540ad874c9003226447088009053015c3bdc59d0a3a4b6a15dc2bb1679141644c88e104232b8457290dd15a506b61e08761036a0fbc2ce87bb11264464417882901ae03e418b94330876080c8e486e90dae0e441b982cf04221414496877b035920a644983c10ec220a2417c3c107de167407c83170b324934a08815502b60e443a693f30dae0dcc25992fd098d201617082df15a91fbe2618b548e93130c2d1463d8c52143a1cec6890e3e269a13fc3b507e21d8c402927d073a1cec13f89a68917122c41787ef0c79036e37180da86331e7c41c40db8e920dbc06d43158da60c6418a47958a724e72036cf7720de01b47a74415a4fa1052120c241136901b603690868e931b8c36987490f2921360f5836e8e9b502419d839128a50c5618a824886770ceca04424387221d3412148298aee1e0c4148316906b0ebc2ae818e905311ac0d648258dda1b641b941ad830a06b2410c3912289207e920916b27ed20161c882f106de0b1a400cad3172e2b923fbc3ef030a49f405c83208fbb559c6fc479586de37e23c0c21122011a3e347850a8e4f0ed440645c18b8250ea386c59d12a119063b1859725b1078602b808b846e022c0f0802301ea1e520f0c08b0c82160c393882503c2008c016c02d08ea03ac40588d70e1a352c4ea8afa8c8308dc1ee802305aa2aca0f0c1bb0e4d022e11b81e105aa022a0f0c2370e4e19040dd81e10fba0e6c01187812ab62a945b68b6b15e619f41d9865910e51e0601183450a421e0403093df16ad0d161a28aae8fbb1c9c11b87510626008c16a85d28f2b0b5457e41e18ec627840f0478185aa2bea3a0c523155519061ee8641157e21344bd4641957e0e6c33145d395e6148c57c4039967a00e45a345b78cb20ec42db439b85a20e6c4f0437185b60b545e94069874a15741e885831a0a130444c889b114654ac87e880b0fb60b8c8788dbf09ee0fec034814306e202640598640846f2bfc093c78107ba1d044008ab51626174c11b83b503ce1e5409392c116011e560f383b50a2a06ec3ca8ba10fa30bb4a8245d3846e1f743fb4237846e2ad45738583051e2c1211bc5d3046e160c5888ae70ea21014583423783762e8c5d287d10f5a1d442ab8b9f0982467c37d82368ba72f8c5e78be50ba61d442c08b87080a2f72400c74107f21e023fbcb1129f62c221fcc7a707f11f465d194fb17411e4e34d86a110e51d063c087930ffe1d043ee83bd0ed2008c2ce87b90d022c223a0c7810f26) (q (ReplayFast.packedGroup 6 0x4a4445d85b90ce2175c32482070e61031617d801701f6078202ec2d3167d00e616a8126803f0bec00b83dd1565006627c877a802f006401c801701a2017492181eb03d2031400f8a9282bf1e1410e405d803216740c58901003200e400b80d1018a057c55d4017818a006456386c3003200e406282110406090c00b805d05c22f5c5c28bd517a2156c1178f62848708441fb80192325084610880c50032015c120c51d158d084601c8313002e031400c859d15761c9c12187b283a7235446e90fd0fb2074a0a5c80b0295074e0d1814ba1fa1d740bf81a50392052a062c039018a1b9492180d1064e07ac0e9801f9bea007c74e41d38b3a006401c80c501a2070c0afd24303d604cc37282cd064e0ed41f1950505e20bbc08a40c5802e09040af821105c200e4120801702be03141088583049623540e980570a3a2be20e9cf6303a61adca9e8d05190908460dd8aed04221cd2062c89904960b8444c824b002e057c0dd82410422015c38680c4849743f401c8133002e057c09a824b1bea15d409984c903a656a209ac3bf026a00148d0415f803216744808017048200e4099859d04a2094c46487b30f7a0ed4121805704aa468403682ed057e1f340af42558a3a2cd46df881511ae2aac4488b7c84a700642ce825284a3005c12080390032167457c851d00ae070c12a8243848609443394255848216743d9872715d9094e39381c284a31d8c09984c90b26090c8ae865100be1122125c0571b7e2baa121c133076a0e74121824b24720c84ad281eb05e20dbc327424b8dda1b64128424384861b641664241807209043c28202848300e400c859d04060876a7d81c2840700e43758133002e0c9c6139239059a0e2417882ef03d604561b9872c8073006401c811505c22aca08ac0190072080c08a4135877e0bb415f806d0f9a04d4017420383762aea0f9d2c10a2a334a01cc039039b0b840b840cb81962bf20cdc12b077e060c17683e9082a4ea2065d2c115d500e608a803900ae06ec3ad40c59132226c87e88d71b7e07343ef8b28807308740f99537263e0454101812b077e090401c8ec90af250a40cd838907220314065881b26d205ea01cc583007109060dd8114843b07cca9b8115040608462c181bb0072074e98f812b077e3b242bc819b018a032c40d81d2840704ac2bd82a90dbe25a428895d52816180c00f41f3822a06ec57641d3812205ea0e6c42f19b5068628a92c118e504be6458515191904560978115003207cc8c841158ba6045400c8a9305c2068400c8115025e07340978115003206840e9820317fa10145fb4203825e06840f9c3e303e907363a88bf90a422fd20d0c0190cc604561708115154a045409781a107822a7c3d6880c83431d0408ac12f022a54dc2c18405167e1d445ac4115825e0454a0f85210a2a160c202805716761b7c2ce88b905321eb43a8853b0ea61d645b186fb252253e46c2405d87d2017208ac2e1025e068408a8bad022a04bc0e98740822b0b8409781150399074e1f8879f0dbe1f8c13d83190a6e1e6c9488758839b068459f4115825e15742c181151016226c2d185230a2a015c45b84172ad904562ae83f12b46352c08881cd0f3e1b7c3f1827b0632396c1918537167a180c08a41cd83420aec5a28417035b146402b41a18f461c9a097c12f02e32bcc2908aee82cf11dc59b412f803225ec0978167177214845da4167825e160c1478aa082bf07a4017415982965132097d537025e263c2c18159051e2d320acc5830a2a148402b88910656235c25d807b16ad04bea42859d05c22cfc28a81219332015a02ec20d2ae9005e00b805d2a6e04cca2586eb1d8a0c8a076d44d000e28d202ec05d01da06ec4d540ed81da2df42938b5481db005ca9b813300ba03ec02b89ab076a511c1ca8ea10d6e0064076810b0b06562cae088dd1102168c4f087be82172b1c2938abc81f7146c28e8b5281db2be42938aee81b7160c55d407f93c2015a033c31f000a03ca02ec01700ce04ac02e8ea10dda37d44188049003d019e1fb8019232101764e382dd0ba5014e0a48124802f167400c801701b61d8402e80f302e6014c07680670216057c10e850f0d1e4edca47853705e25152033c59d0032005c06d876100ba03cc09980ed035a015a00bc05301b603b42ce817b002e06ec154857b0f7620c432280fb05da185403f8166802f167400c805d01b6014c0e1806702f6005c1899536821718fc77b406787c61d8417687cd2752468431c93f30dae3bdc4d187b080a7036c3b0859d003201740768053026604bc09580f303860734085812100ce05c4129918880cf562c2828066824305cc23c8591096d042e679810b18aa148c62c410b8a2a4b04618405381da036c2ce817b0242042c02981bb055215ec0ac87bb106219149df8389072216e4714405381b603b40bd80192b7a04840858313027e16740e181cd2b16014c0e984bb02e2094c69d83230dae0dcc25980dd03422064474821083a7019c27a8899187243f4a2640538032562c06d80ed02f604840858313039a16740e183e302c64c7c09f805d03a612ec0f980530cf23474572405389760b2416383350722269416680530c4a1ddc7f987be83e745ac46192c50c4e4bb20e9c06709ea22644948c38839b2f142918bc88217167400c810a824305ec0b2952881b7) (ReplayFast.packedGroup 6 0x20400b85210a4614545ff8ca9040e01ec0e6401d81b606ec04080db002e148458c801d11de2a8200ec5210a2a2a844ca897b00ae20242c181af21fa10145ab944d169604fc49e801c840f081c654421d8b460cbc076420793522eca03dc5570b062ecca3384051016337c44d85770b46169c25d807b19d1055660882a31811036e11f8aed040e08fc06d8253043a05542c1812d168a147402b8d630822196c260832b04a20d0c5a340db847e2bb411f808102aa092c26080db0a81092e125823f168d09562bf858317f5092e103824b00ae23cc129c23f167e08fc4b2424b8afe081c1e38155049604b436e91b1055213cc32880ad08220946260873f1a09092e11f875a843b08fc10e42438a0636120aac23f02aa2cf211fc243047e0b8412583a104a1092e170824a84a30f442c18d051132228c87e87db21e2069448c9435027e037457583650ffe5224566424b802e2ba2121c2e102aa2bc211fc2e101022aca119d47d11a908be596821115b107fe1198b2483e70f1c14141cf8a2a2b020e6c23f0a46149c670415582aa2bb40408155039a2aec5a3858303e507360e681cf02aa08bc10341cf82aa015c2bf81ff00ae05541038515167e073c394422f918e118c66841cd82aa2bb4040815517fa081c2ce81ff039a2d143dd93c70a462cfc11780570a3e2cea0e6c155040e073c4b54155839a0b841038081002e2acc574815515fa090c57c86f115f6231c361424384860b840aa8afd01022acc2c181cd0c862bec2ad85a309862bba121c2e102aa2bf40408ab307a2005c57482631132228c87e87db21e22464ae383fb027e2bac57c83650e220d4c566820d0ffd0556170801715d2081c0e6818304862bec0e78af9086e0552121c2e101022acc1218583002e098c2ad85a30493156c3c9424387a2160c00b826311321f9c87e88e115d606941ff82b128fa2b9a119c13d166d08be0968d6309360aa210ec0811575055e28d8b3a8247055c0914211a7b619e4326415f91ca20540af420781024642101c2e906fa36fa0dcc74901db226487e944d1136202c2ae83af106a56fc05880ff21fa05fc3af83df039203b20b0c16102f5058e0b195ae83432f9c28d8bec830343f4470815f92de513209ec35900a5031609e818709d102060da8081018a1ffc346915901f233fc25940c5836a0312098c1850b3608041f981310dc214c409c4131830a15c432084cd07e6179c09885da818b0204a2087fe81030314040899700ad05561688056810306cc040857f036a574c0af857f002e0604682840501ea2ba457381551d522baa0c0cb1b167a017416d8b2d1d522c1a0afcb63080a2bf2068c23316c502060d980d1036a020439482db0a3a2c3c7548b348103031404081b5002e0604068857f02be06840dc8aed03ff2d1c0f9c28f167506e62ae82db037207ae15781e98d3622f20dccb371d522c420d0c6af169106060da80d1018a005c0c08081032f2abc54d8a9f086e2aaa0c0ca9d068a3aa454c40d1836a0604068851d16fe01745a240d1830206d40628329002e16740684181836a005c0afc12f162d055644c88a311c21f6c5cb8919169103f67e885012175034606887fe810306142cc82010ec21b740c081311312057c7dc837f0716221c8d8873902aa1254279846f02f203f4a9381b90101057e3b08599030a1b74098898902e610ec2798155070611bc24986f282ab46c4248873881a306142cc8201036a0fbc07c8317249a055417c80d10f720f240af86e106e64bf20afc4f306161d640cb84230c660922068d24d062e03e423585990ae206143b086dd026213cc21d84232866124c22840c5836603140af80c501970b8457940c581a206840da80c50a46229c5a240c58196068406880c507ba229ca33880b10ae148c58783cf05a6571c57c41a18a2a015a097c2e115d1034609781b501a207cc584412fa23204bc068815f836a2cfa097c057025e034458482d315e504be068801716da2c7402e8ea9165d03460688521036a2cea068c3f7018a1ffa065c0cb036a2a7a065d57b018b145488c805680bb2e5c87b8918807302d4174835d061d007e0c384cd0c81005e17d8017003e00e41ee805c803f0ed406294cf076a0bec00b8127003e00e406281e10afe0f740f480cb037654145648a9305ce0ec4565817d1159032e17d801703c2145401c83dd158101761b88126803f007c01cc1a1019604bc01c812b02be031400b80d105f6078402e81268343032c09782fb0072057c062801703c2049c2ce805d077e13e43dc868080bb145402e40cb81960bec00b81e10a2a00e4095815f018a2bcc068c6e5112a490c0ff80d11bea274474e82cd03d6132c1c492290c2e39040e2879c81970bec00b81e10a2a00e40628af319f6032a097c1bb00730bec00b803905f6005c09380c503c20684097851b040e0ed417b412f83420bec00b812703c20844176815f05f6031400b81e109f20ed4a828515025e32241388b9a8343068417d8017024e078410182118a36081e16d8c7484070fe406241a185f6005c06581e082bf031417d801703c20f74093859d040604ac0dd9405056e057c0d041f380ba2bca0d0c51503420b4c0f98cb2834313e40d0812e84070bec00b877303d30bec062801703c213e414c853f0a6e1d443d688b90dbe1d843a9875903ae))))) (q (q (q (ReplayFast.packedGroup 6 0x33c15b958a819f160c6ba88e90a2a19f468e88e510161d7c0bf832f0a3a12ec26184fd1096119c00e85770cd6128405680cf0cfe2a94a588bb281ab0a0c01bc02b0a362d5a007c58301f6003c11b8407160d003e2c180fb023e0abc02b802b001e03540f68037124635d468e88e50486051c0dd80df07522a8a0f6c0fb0b0603d408fc02b16c6101c59340d585b6035207dc2af00ae160c01580fb16262c1c6828181113103ee13f82af00ae03ec08f82db01aa53ec0f680f50a2a2d620f6d4fb037300ac28a8b6c823f00ac5bf80f516bd03ee0158b8101ea2d8206ac02b16922cf407a8b0280e354ec55d4035966e204c596402b805601c400b8e4b01f6167401a81c281030ef40f18d0d09c2361a036c3bd00da03cc17691a10f9a07b201ac02b002e01c43b183f11da2060c438900f006a005c13983f101f61c34920868d0b4100d6015801700e21d8c0c183f11da210e401183bd042e00d419a81b88057007403880810056392c55b408183ce15fc0158081023e1ad406a807101f6167459288b11b7e379458a411f803a020406a8071023e0fc41398763078600ac0f3857f03fe38c441385790046060c2da854483ff06cc5f4826117e1047e03881e70046060c0ff85791c6216d408f854483ff03542bf802b03fe0e9c2478b1a83ff15fc0408071005603ec2ce8cad1a0a226487e8de51b7e3282040c01d00e2020413d802b03ce07c628e8b2281030354038801d010200ac00e833d055e015c2bf8b1b16462a6c68288a30fb60b8c4a08ad1051e2c52040c071020a0abc04041b9a4821a3413c40d5805603ec58b407180e200ac33a4071850603ec0ab402b80e203540dc801d1c96079c2bf802b080e07c409881f385b62c1a0f8c01d03ce145416d8b0883730074015809f1c961a1206ac07101f600740f3802b01aa04c43ad40d581f600740f3802b013e15fc0f84071856206cc00e802300ae15fc0ff85b501aa01c42038abe80e3008c02b857f00e20e8409e802b03e601c420380fb0b3a2cb46f28b070f7e06e206ac02301aa015a0ffc2af003a015c0ff85790306190401580711c62047c0b984d504aa145456085150afe0e8409e8b2e84ab0fb438541ff8afe035428a840716b1035601580d50afe01c41d082fb01f616743428de503fe2b22038c1b3055e03ec12a802b00e207cc07d801d0b6a07c65a38407167901c607d896a805700740159537055601c414c9537003a03ec13f8b450d5a0abc02b82ab0526228c3ed891904fe07c214cc1b3005700ac14c801d055e015c2bf83a104fe0aac563813d03e305c459a402b81f6464416282b1055e015c2bf827f13f20aac17d82931132228c87e87db058e0b6c48c8b0f003a0f1c0c1802b24821a34064827917e603746e840c9a4821c6c390868d078e060c2e3802b021610f449f81f104f20cd430380c9053d0b1e07d8b4480e3008c038428f89320a3a040c3c7030600ac13983f124821a3404082c6858b0adc15542bd8b6a007215bc3b900390ac607d9190855f008c00e42ab855603ec38642ab8532007401180570a3a0a8e16d8b0e853303ec4d542938afe1474ab685a2851f52fc10689168507079c00e41c787aa071a07dc01d0046015c3e780fa84ff1b2400e4279810221a213bc62306a5098e2ba951484a71a0c1aa86a50ea5080e0bf820284a31c3c3ab424b8cca197c39d4249870256ea11fc6d30c2d087600e83c523621b741d2817d1132226c451880b0fb643cc1fd8111060a0bf4184821d04ce0a4c6fd8848843b0f1436e894f09e507ee89788e48297052c42b414f89f2053a0f0c4c1115507362c0855d115106e62ad875d07a2160c0bf83a12a56168c155889b11461f2446b87db24c60bfca1a4187874e156c2c1824912b505c61e28573066e0c941e28276826b0ed431c408190860202093c3a10b9904360958134803f15c400f408b89f2022a085c1870919040e0c28902801f0a0400740ed85f6078206dc10d0d65030617d8126817b0fc415e40a98aba0aba040c3910d2501fe3d081fa805b1d9408140038182000c05e401d8102003c06d81bb003a2acc2c1802d001e01fc578401d80fe1efc00780db003a15cc4c2807f03760204559858315fa53ec07685a31132270c02b80ed0b06168c44c88e1015103b62ae8559173101fe03f800f15dd02a657e95c915f101fe00e800113c2146c02b4011a632004203ec57d16c5003e085801d039a003c03e8b530002160c2028b4b0a3a01fa03ec01d039a042c06d800f29f62d542be8b4b0ae2160c1cd8659085e0cac02b85dd11aa12ec05690fd08d646344d88dbf0cf62cac0c0843516ad003e0b8800f00fa149c5be407d803a036c2b9898502160734293855d16fe01f42c1855d03722dfa007c01d01b653ec007810b039a15742c187ef0b4622644708081170202a407641cd81b606ec55081710399081e7ab8224839b036c0dd8aa101b6073429381bb1555073606d801d037653ec556400f87ce1e9c00786e1027105c60858583051d042e0b880db0102073402b81af0215073628d8abc82e3020455e81cd02e20a3c56441cd81b6020400e8abd29f6149c56341718b022b2a00ec1712a6e036c0dd80db003a02045608aa52b16160c0e68057035e2d345b684c30439073628d8b4c80f72a4ca578ab6803b036c0dd801d01b6) (q (ReplayFast.packedGroup 6 0x2cdc59a87610dbe3b44766826b062e49340ad840b0e99003e01880d50032005c0018273004601a41f7806d05060144007802b0b3a562c5568a9d0d821c0c3678aa28063035400c801700060144015859d011a1da43dc80310032005c0018273004601a41f7806d050601441de802b16522e5c28e8061168a1a0459f408d8062157406a8019002e000c139802300d20fbc036828300a200ac2ce8b4716521b041ec870303c22cf2018c019002e000c028803080db0ef429a8dc302ba172c421933080d3006400b800300a2023a00ec761021601b200cc0a900d20064001801d004602340da80c328f60682054c069011a030c141857f00322c5c05484c3163101a603480cf0506006459294fb03e101a604682830a3a000c00e827301861574067801912122c5c59280c1163613040349597156e19e41f79166819f006458e85150505030e00780191535023600c802b164d006600c803701aa0a0c28d801d000602340da80c328f62af2061c51b16a902362ae82830afe2d540f58b3a806f0a0c28d800f1541006600c83bb00060f8ca5380370506147400c8003003a008c01580cf011a1574061866b228e06d4056867f101223840c0815481870064141851d006e007400180cf011a09cc1f181b501850236141800f17524b040da8b88806f0a0c28e801900060074139802307c6042ca7e81b5019e00dc0619125011a532436a86e7041a121c08a40c3aada07345634037a9fa003c5554019803200dc073801d0506147428a805d01da030c2ae8b2f296201742c08003165a341426088992b2e060433c841d157103b602e8b3481cf26ac01b801900060074141896b0ae61b74073810301b603d2073cb2925822aea018c00f153d006600e8283078a146c00c80310506146c28a8b4c80330a0c28e801d01ce00dc4d58019018215cc1e9800304e60f142ae83e9005616743dd956d0f06454446586d504761ac2073c2830a361454007801d01ce2a941e280318ae61ebc36e91b10db619840a691570eaa00c435840e7801e00ac0cb40378506147401b851d01ce000c00e80cf01da040c06d81b90ae61b7407ad24d09e100de0ce80cf003a06e4a58803681cf039c0018ea901db00ac56540e78056067400e82830a2a2db40608036819f00ac5bf40c380ba003c54e408f801e4642046c3bb005600741398921224a19aca06945911fa4b0c10786f4808f235c4094035830604ac8d08005048d003e00781830006007414181b30afe06ec023808d011e030c01a8ab71592439c1d3848f157d00d6141808f2582000c0c1801d036606ec02380c3011a057c46b80cf21ce082c01a40cf830e2c92061cb171576082c04ed2c11651023e046801d0376011c141857f00562c9c5c08b4921ce0e9c2478b62811b000c00e81bb008e06cc141802b0af61b6c37c8b27156e4b040458b14808f02740d98283011a0174067808f157206cc141808d008e027406782bd011e01740af88d70069023e00e83c304c6030c0968575000609cc04740cf8506073c141805d07a60e8400e80030a2a2cbca6181d106ca2b6a04ec047050615fc001801d036609cc1e1802b17022b2c1d6851516da15d40dd812d04c62d24061813d1672023e1f4812302524da40b04047800600740d983c3050615ec0dd86db0e2a00dc023808f0dba04b409b91b124b613ca047c283003a000c0d98715006e01740458515165d022e34b857b04e60f0c0c183e9021614ac04e812906e6086407b8868808f007400181bb0e2a15ec0d98283167a2aec2ac92c10982467c59486fb02161a5ca8b8128806f15fc001802b16922b2c1278b630742156409e952b16720b8c06e81a915c9003e00781bb050615fca9b82bd0a3a2d145af826116f9003e15b800f055e015c2bf8003036614745638b5f2582341459a947d1131003e015884e8007022c02380cf0b02023c00183dd001e2a645818b1103d202a2007c047019e1604047800307ba00ac141800f153200dc581801d018e0304583821d1a09003e047800e819f00ac589808f8116023a060c02b0b3a039a047c2db011b00740ab81e6811706d400140478366000a01bcb13161e10dc5814003850600ac0018ab5159600dc564855b011e0cba01bc00300562ad45658515158203d455f801d29620902001c00301820f6c17d80ed002e0ef42c1804709ae00dc96080f51aea19f44748d1d1102051c0a1808b011a36dcac5832f0a3a130c067891b09d62d52067ca9d0fa22aaa046c01701160ef4ab18b2d0fa20a4a045c4e312ea2cb201bc03701d9011e00b828105f6022c07680c10b06023496080f51aea19f447288e91a3a206409f8147146a145406f8b5912562cbc0238b6b030e0ea459f81bb154902360dc80ec808f005c015859d0362449436086d7081a1f94469400380060a0c28d8b04801f14545844003801e160c1ed80d5000635d433e88e91a3a20640d280e1050624242c181430a2a2c7400e85b5153613ac28e8b2529622c8a001c28301aa003c23a80cf01f6156c28a83ad0ebe0f6c2c1817f1aea19f42db832f11ca239c47488e11a3a21cc26185030a0213f446b87ed028e050c12186550ca61a74425876f01be11a43fc86bb07521fa43f884b910ca128c00184190c3a0acc0fe87c9011a0c0c180804681f714545b5801d0b6a562c3f7832e819f) (ReplayFast.packedGroup 6 0x7ae0db9119039b06d401a40e38c0e038a021c3b3039a010a0f4c2db0691079e33e93df1a3a4d1424288e4808716243af804283c30ef417886d3063d07460e8846108be111c79041398f4a04e20e8c4af08ca113c85a41cf8ade12aa0e6c5892a3906e69d2842b220e23c20d9c36b034d01be10683e9289a01bc51a41b18dfa069a041c7ab0105069e1e9919a815702ac35841a58ade18c20d0d33f07fa1c3c3ab87530bf2185a0cdd55512e1010e0be8657008506660db8ab280df037409f93ef069a0e04037886880cf0bb403393a8830f1eb40ab417180d222440b8418181e64682086c651027a043432c8069077623c20b8c1bb026d05ae262856d0fea17b2045c56d1f59014e0458052821b03ac69c814d0cb604f2004c00913460e5c1c2805f0ca22e42002c395000a0c72030c0690cae053201bc12b002e00dc1b08152806f018400b82ed02560dac096816b101e043401b416b802e04ac1b5812d05da04dc48381c307d6217c8e5821500320b4c09e83bd03c6356c80691a10d6e02e40888ec700d10586034812b02964b7c09b415991ca23a46c2880b11ae20648f2815880870ecc41b86cb0bba235401d90fd0392068c02181a482bf2674977415ba682204446f8836802713242b787610b1621f400982650aa6191c39d90028007000c0cc4157800654620aac0031275054e0018b32829b000c5ae414b80062d9a0a3c0031589050e0018cc8827b000c57b413780062aa2096c00315bd04ae0018b768253000c5bd412380062d42090c3df0b1216ac472881518da068c37d8376823f2aac5918b6916be09bc5be4115822a06a415f8334822b52fc08a820d03ca0a7c88985f70126097a08ac0270352045414a820d04b60284a514115a97e06a4106827301420084a5b9211294624740f291130bee097a085c27329ce449a082c5f72225040e2b787ab0b6503ee3b2876700c903de3d280f701f503062b780c081f70fc43ea40f78d9a4f9a06ac1e3077a447c13a91a08177000c5a18b3306b22c82013c027101e0bbc438409b8ad20e9c3ae88cd269205a421f885510ae194c32b880b2682045c1818849013602ec3f582db0f81032636e904d2519030e2fb92f681530f442b483a5119a04940a58854811f0dac42b88cc811b000c01381bd011d022e0458beb0d7a2fc2045c6bf13f901b62a191c4806f000c01b406180062c845a1836716ed00de5a18af705a62c32013c1bb006e01840078057004e51e4036403780c206f401b406d800606cc0de8b2116862dec5628b3300da0e847ff85b5005501b600181b3037a003c02b8b2116862de45bd8ac516662d741d08fff0aca00ac7b392628057000c590802b16f101860078057004e1c140b5850e804f06f401340538fe6303a013c003006a06cc562805316f616240138b7916422ddc35f8b4306ce0e8406a8b5d0aca195c43982e30d3219e456f8d81297e2cca029c027006f00d40078120804f000c00b8b2116ee0d9c001803503662b140138b7b0b12218c35b8b770f764f1c3338b51011618b46c08b32804f000c00780570b2200d438a8b5d07e24904346871f0e321ac45a884c7004e12fc83a403580062c3416d8b42801f06ec00181bd1686032400180c3025638c400781b3006e00d40cd81bd16862b145ae8b33074e15940a4805316f602a435b93971ac22b7c173835f2431014e00180c3037a003c0d98ac516860f4401a819b166605242c38037025638c45ae808d034e03747be818307e209348af4037806e06f403440378186003c01a819b037a1da40d9806c806b06cc00180c3037a00dc0348035001e2d0c5bb8ac500c20f44176810d285a2b7c2a68b66806b00dc06181bd077e003c13981b3006a01840344037818606f4095800f0ed21d840d982a9002e00dc02982ed021a20c2029c003037a1da40d98761006e2bdc1d18052806f030c0de800f0306403c0188036818706f406140f58b1a154a061c0c301db000c59040c3837603d400b80c300062ccc1d681b301da2b1207ac0170006003c1718adf057e0d1c06440ed8b0e04f2073c3d3270d035600187690f7a2ddc1b386bf05c22bdc2da93c48187000c5bc80d5002e030c0d98003158a14b459940c3802e033c007857b01ce030a06ac0030186003c06a80ed19ee303400183a10b0e379409e8cc081db003c001810516f5039e36d808a81ab000c66b810519b1030e061800316ee10dc5a140c38366000c5bc8b4316f6030c067c00301930b8457b40c380062d0c1d08ac50b0e030c09e8b328187003c27c8171019103063d5860e81534c743b7408f95ee0b845a1408d808e2052036c00300d250145628b3325822dea034c00316f1018600b8003074e014e5628b771666161c1b08052806f000c0958ac516f22ddc5998b670ef20aa41b087010682088a018c0030a322dda015cd3f16cd008e00182db1619003e00781bd0033000c586400f85b6003a00bc0031685003e00181bd03762d0a001c00f01aa00641418017077a000c01b802303f62e5a011c0190506005c00780d5006214542ce802b000601443b487b90ab6054c139802300d20fbc03683bd166a1a04597400f8062003c2ae80d50032005c0018273004601a41f7806d050601845cb88e510165604056911f2821018600c82830a3a005c0018273004601a41f7806d077a))) (q (ReplayFast.packedGroup 6 0x640348893029604ac2928122803300340ab80148023005401a8147005604ac0aa800d003246cc094813709f20144076801100d20eec909401980ae00540068035028e00ac09b803701da01440a980311b7e052c40a88931016235c03491090d6e275432886b9015a043405d91470031014600a800d10fd00de00a800d05f6055a006c00d002b00d40e1400d806a00ac09b803702a6003400c805101da005402b878b026e00ac01a803702a6003400c805101da005402b814701da04a49f487b328fa2024a33814b0992019c139848906960c6c2b3814c80cf02040964051801a006401b8153006a051c01582ed0f9a0ed40338051027a0f8446480f303024fcc4d1927d0162077c0b782df025902c602882ed076a04a43d987df017204b409a944704363bda00ac1470b0e04ac28c814b002a04a43d993e92b921bf41dd8573025a239c4748d8506d218bc3eb881901ba1d1ca2685010d6e1e1c058921d010102c67d89064802b04ac0a387a300d21afc89188d511b643f43eb80bd025a473c10e400d806e054c015812b026e003407680150f4601a4a57814b114202c402b4015805604ac01a8147001a03b44648037025216246ba867d11ca4d1468e880b01c2037c00a80b18a3e048a00ac13728ce052c1d5815500ae1c1c0c7856713c20532006c03702a60bb41da82a7006a051c0158137016200343d18597002a05840888eb104720b543f0813c802b00d40a3813700d20f6c09984d705da0ed42b482fb0b4a4fcc35b86d92212185c4f980570b0e074a006c137006a051c01b8153016200ac0aa81290f6619f400693451a3a202c07080df002a138c0a5401587c20bb409f834d06a218a42b1818f0222046407f85a5002a4b0c91e814e81630bb41da83e107660ebc034813d0f4604a4006880b05b20a5c096814b0ac6063201bc035028e00ac0958137065200dc058806907761e8c09480030b124b0416c8d750cfa361402b812d11ca239c68e880b1082033c07683130296158c07c83af031a04f207cc5631aea239c3eb88e510160b64096817d031e064405681fd024604f431688ad065a4dda067c3d707560ba41ae833f0c9502c609b802b006e04ac0be875d076602c407686bf2246235446d88dd218a20f43ec826704d24f2435c813d03aa02b440340b1805604dc01a8147119204ac0588809102243f446f8dbf106e479402b814d13c2052a058c137006e1ae405680b103fa0b5409e40bba682044435c80ad076615a4448876f13aa04f435b86511c1602c616c812c815f05649d0408185be04f201bc137005600d40a3808100d2006409580370d963b1c32c86bf027a01440764037810201a41d9875d0f66232400c83d7025605f401b80af01da0ba41ae86bf2246235446d88dd109220f43ec830d0d720754056828710c204f2057c11100d200641eb812b05f6014409e88910cb215f446a85dd029a43f405780b11b7e015c05d819f01ba490434689e110423ac205dc1550282051400a81230ffa149408e408180320f8c194812b02aa1e8c0948003258254046368d8500ae03b447288e9062601444058819029604f4a268563075e05040c785d5032100de3b4875d02560edc1da813d01da05c4174835d0d7e236c46f8851107a0dea01ac081039a02ec0408137036a005c1d2802b006e04ac0948223034e1bec37e805702da364c01a40bb81f2524201ac035010304dc0da8017074a00ac01b8233036a005c06780171c96008a01ac15d0252088c0768137036a005c1d2802b006e04ac0fd8437042e069a015c035036a07840a98151006a04dc00b802b0252020407681eb00ba015a040c017017604b41de823b0032020403481e31b0e182443040bb85c6005a040c18507de0ef41398e130ec21b7c7688ecd04d60204171812c810309cc1de81e3093212746c34061874a498c4ea86b70ca2102c6ad811125ae084a015c153002e0f341d2809f00d2018411b83fb10ae235c09890eb005501860348153002e02ec1af812d05b6154400c80ad010201842ee41e183c2005c01a8ea9004507860da803482a304f401a81b502a1061e5cb805682a30b8400b4035830e04a40a381c3006a078403487ad05aa04f4a87867d02ae22e411a866100ae17440a8815283c304dc0a38187025200d40aa81e6806b070c0a3818702520f7c01a814d026e00641f181f5008601a20c3c1c307f2090201ac18703c2006412183f90069090e11d82418f4e055a11dc2db002d07860c394850385020604081e303c10866a33913108d9061e0a3813702aa04a40e18219003208ec0f3818700d108ee10c80190386051c094813702aa1d440f380688433070c0948147026e0f8c10c875100a201a409e83b3112209c446a934302a508660e18129028e04dc11d94fd00d20864a3d8659027908ee0e1812902a604dc0a3815701da0eac1f187ad268601a446a947b02e204f20f3c5690b6e079a11bc0170ed2018421f412783aa049c41d89188467005c0948003034e088e2c281eb00ad087631783690e8d086611989d481eb15b423580f4842f015c37d946e842b10a4aaa8532841f15ac952402d8f06454401688e284170854358891c83ff078c14e88330d8e025a0fec551100601a20fdc017029607ec09b811b01d907ee01b8129026e22340a541f18cca09120f6cfa90961) (q (ReplayFast.packedGroup 6 0x27d410b8f5e80e7012c2fe863504523dec7b8813117563b6440e825723a23dcc039822d032a3e0a095c635009603a408380030bf217dc2fd85fd0bc608a48589001060e0a340ed881d0d2a2174857812b09523de2095d097216208a47c284c501d61f0c4a2888b00ae04ac6a6903704ae07f20cac5c50b9249b493c81fa82b343240988f34820f03a402585fd0bf617dc8309081020e095c789813120dd041e34a90870952084a074c04b03aa41ec2fc85f70bfa075402585fb0bc6436411482252146436c26d80e90cae0822045c3231289012e00185b1020e000c3d485f90bee07542fd86350096022c0ef80eb20e643543a18af905c22d12025c5f90bee041c00181df0c6a17ec2fe821b00960c8c052c94502b1012e2fb85fb0116073c10e804b13ea0654052421d83aa17ec0f8421b8bf217dc2fd8003011615ac27984ed24a2073e92589f4820f000c0e0810703aa17f42fd85f70bf218d43dd87b50ed216c4114822520e6426c07490d4820f000c2d886350006184c2fb85fb0006022c2fe81d5044a086c2fc863504521da408381cf01ae08744b182170e86427a10ecf5901d23d4210dc00303aa17ec2d8905d025a418a10bc47d05222bc2109d06f205e3fec2838f7684130d6c5d54203825a41120fec1fd027a005484b41fd9e4e04b478e41fb80e60cc20f8c1f11e2e04f484641f585462d120f8c015025a3c7a0efc7a11f0907562fd85f90c6a07540408b5f0006077c5ac888b03c3050c02b41df828e2d7a0eac003097607520ecc2e115e107562fd85f70115074e37580f283a31e848d941cd8b6202c20e1c7ab251906ee79990c7026242b20dac1a1214906c61d283a3152d06be29c81650a6e142a0d2d4330ffd068e74b88cc8343052c09690be8337008c2d8818d831a04f40cd419f86c217920cdcf270252430a07ec0fd0a0613fc7e540f580ea008a06dc33501ea036c4a641939e5e052c78e419180923ea20c6cf2f026e3c9a0c0cf5102963d520b8c4df0e8632ba052c58d0de602948f8416f832612020b6c06910a903b69ea845c819f033c38e81f0807306b40018039037a2a7a01cc0030f4224e400187a102da15bc2c78b3d007224c43ea837f22a217fc28486ab0c2d00e600187a123662ca40b6856f09ae1ccc354816f01da454437483c5162e00e4576416f8d521c7c001877d0d6221bc57682d5160505b600187a10ade163c3bf80f307ca1e0c58b8a9f06fe0f143cc8aed0a32015c8d9824b165200e459e4161809e00420aec2e3153d055e0278157085505660ac8135025a427a0acd09301f242e20abc56b09cd055607c90a682a72a5416b8a9882a32b5416c8b02829f16140d8414da19a04b4859401588b600520a5c4590029051e2928014828b118400a41438a3e00520a0c517002904f62278014826f113400a4135888e0052098c445002904b62208014825710cc00a412988ca0052091c45f002904763168014821b0f5c10140bb81760412080c3d124fd03fe9b6819a80271e84009408d87ee0232002c387000903ce0d28002804b009400140ef8412000a05fc0f3084e06bc3ff809f035e03cc077801510f20e2c1bf84270f4a1ffc49c894f017d03be0798879071a1e9407785930e1e106c12885bf0a721524264849681f3114c00a40f383d606bc0e180ef035e0232077c0030f4a0682076d1510a8e1dfa070c7090201037e0de800281b7134c1b940cf8b9e07c205ec1d9000502ee30f9291078a1ac43558782817300542849133091502c60778014815f005431f80ee810312fc00a40278ade000a011c1d10029005e2458014801b104c00a4003801a005c011800305c20b8c09e8027025901460078056803715c42b483b31016235c2ca819113aa152400d401580de0054028814280df070400640318992493a00ad13905c200c45ab8123037a048c4c08aa100de020442b8b5515de09cc1718ad7002a2c6427d911e802b246400a408195422d5446b8123102621145a5403f82d60ae201ac46b0ec2449433583c5006a3fca018c2e3006100d67d680cd232a06e2018cad7006200d45508081024644e401f8abc810302bc058880910aa235417088cd16aa2bbc35c9341221202b418480808163178409140af8246177c89c812305c2233457783c512c219aca618273053a078c9f64031806200d4550403180622d5417080af16562bbc08a9138815f0f4c1708b4b15de195c2ee843f015a0d64040c551163100d60de81228063048c01a8031157a01be0db812280632d4c0188b2b2272530c037403196a6048c26c803080df16241e983e90fbe0834040806f10aa43f44709493034631b41c8835681030d9c1708c6680df50d43c883a318cd01a62c483df21fa2384a26878d2b9204fc37d897700ad00d60de81b7154208243d587330ed244343d78069101243f41719139157a00d456b406980de0ad4252806880df3294a338cdc80d32d5458c820916a5019e6dd948b1bad01460e08b3a806f14e49714035a89a04fc3d5856f00de2cac6df8057221a24f40604031837a2a82015c0db093d006693d95c4802b2cac55e913905c62b5ca6194bf0d1a2d5a008c42d094e10aa006c1bb0007055409b802b025600d40a3801102a6006417d80310ad20ecc0068129000602ba006c01507ce005400c83b5001a1002018c02b001a) (ReplayFast.packedGroup 6 0x23b422b409582ca1c8c4d9924113f501ce0b280d90032059401980b08033059400c936b0e2e38b493b808b01e900660018129006e04840b2809505da0294433871705ca0924039801902f207343a785f0814b4ed400180370382059406c87b500460f040bc8072812b000c09480370242070405287ab014e025405781b9078a0462053c165000604a405284d1005e133c0e0816d0142029c06283c50542082c4f6416d82ca49da062c7ff066a5222052c1290a72048406f854b0a921644062800309a2133c0e08165014a1834433871702f6092404a87c727de1d54a8386f7245a362c4e787fe814b048409484d1005e000c052847f01420ae2052c1210cee10ac0524169800616440d785b282b343440a5909e8253000c0b28086824305944864119900a033a06cc63f008a0362080d07d02e23e9a07bd0cb026e437a079d0cb025a42c200ac1930252005485440d9813209dc31b40ab828a04d407c8f1481530f440bf8ae3152a026c56840998c7e0114899408d811a3a4c0948d18811b0514110407385da1db42c581651ada46849f981c10b6212b41a9922b0e3a0194026847103da1f843ff406987be010a030cb2f162a086459b4025804a01bc59e4025820e2afc01280df154601cc58d806116c203bc5af84d9165a01a41b58ad90fbe07ca034c02501be2a8c0838abf00e62c6c0308b6101de2d7c26c8b2d0b120e941e889230006069c0a7943503461bec02b885521fa23840348b590ac6103c9a48119013224bc2728b0680c3041c55f80250b12037c55183a5011a2cb47ff89d500c21a54a1b406180e62c6c0838abf004a037c551808d165a0a1457883a51ffe15a41af944915b22024030408d811a2d7c01280df1546041c55f8073163602a487581bf05e62c1a054c0df1546041c55f802515e254fca3e847a811b009406f8aa3020e2afc0398b1b09b20234596836b15b21f7c152953e804b2d8c054807316360fb40128b6101be2a8c1708af1054a0b8c56c40a996c6037c55180731636041c55f8003165a02a45af8361044e015c06c8b610f4203cc8a986d7015603a206cc0df15460e940838abf286a215c1e880030e6e16ac5ac40a981be2a8c0398b1b020e2afc00180ef017e2d8402b82e10b0e052457882db02022c1c0888f7d01ed02360838abf07a2000c39b890502da2d62039c00300e606f45514073820e2afc0378b3d07a201cc001844316c202345ac80d90a3226fc5b1805703a22cb2046c00300e6041c55f806f167a0f442218b61035621540348b6300260782039c06f167a2d7c0398b6105f6041c55f8003011a2a8c0548b630c1a02fc59680572a462d6417093a715e102a6083807316c20bec59e808d15462d7c00187ab157e02a432e828b16b21beca4a40a9820e2afc59e82db160e0d941ac8ad9165a530c0ec407396be01cc5b1806f167a076459e8107157e0f7c0bf8003050206f455182db01363774583836506b208ba039c107157e000c30680bf037a2cb402b8aa30a1a01ca047cfcf0a064332039c1c11679019e001808f036e01cc5658b2727260d9440a8ae513760834033886700ad01ce1fb82e115fa0a9457281bf00e5023e1d383fb02d2023c42b86c5164e100c1de86ae811f000c5b6817d074e0fec42b85ab00ae1abc14081b71596161c04d80a880fb000c09080030e6606f45578b8102ea2ce404780cf02b201f20bac3d1074e000c0fb895510ae16ac5b6408f800606f455785690b5e2c9c1de82ed054a31940478ae482b32e041fb8003037a2abc2b481b715960f442d78b2702b22ce40b282ed0bca0dac5728bbb19e905661e8819f000504860db8aca81d30b84067c00315f203a402b806f15da033c0de8a9703620484579815915fa1e8457d926b295e237c57487db276a25045754159820e2acc26c80d915d62ba40ac82db15cd05660838ab30b121f7c4978acd0df606ca090caf901d2015c0378aed000606f454b81b102b22bf4090831315d21e4442a806903d62aca090caf901d2015c0378aed000606f454b81b102b22bf457d812103310566001801311422bec57585ab0fa5033e00180e900ae05645798af900de2bb40678afb2a4a06f40db8a97156604842d58afd10ae46cc0fb8aea82b32be40378aed019e2beca9280e900ae000c93588d7037a2a5c0ac8afd23662bac1e6895482b3000c1e989550e6e52bc575836b15d206dc5668ab30fbe0bcc57340cf80de03a402b8af901be2a5c0ac8af300062bb40678afd23662bac4df8ae9078221bc3ff40cf800606dc55980d909b22ba457591530eda033c57882db03d22b9c1b587df15990566576800311262ba40db801315662bf40b687908257214c022863e820f06dc00140e982862be2045c63f008a4bda039c4bd169101ae1718150809706840da81372121011608380e9009617f42fd85f70bf208a403590ad21d240640229359103a21740398f7f095206ec86390e504ae47d48274073845206ec8638257209e186c6a6406b809617ec0fe8073025618d40258107000617dc2fc8f850bf617f41148257040604c40358bab0a0e2074865885d040a08b41948333219a3f3c70781751116022a098c12d201101ce02580e90bfa04ac114869500e620ac8be8bab1ee212a480d4073825603a40258107000613142fe869500e612a40ac901b055a)))) (q (q (ReplayFast.packedGroup 6 0x20609883070112208c42386a706e900160bb81fb016a001400580d9012602440bb80df00de56bc001822b010200ba05ac00502f2024c008815901be047c0bc80930022056400286770016036407b811d02010016049809101be01bc98f8005005e02d404040a3a12e04dc85440058122024c98f802f031205e4002800b01a600440ac817701be01bc0b481fb08e6154c267808103c60c8c2ff86ef0d62143c314825c8103035c0d2400b801605e40498011004a0294072817902b2028c84d81550d3e4262005c179012600440ac80a5004a002c05180eb20b9002e07284750102195c00580a3213503ae0b4810300de11d400580150122024c0728b47166e0d64592931f014a426c5a38359164a11d407580b583c60ef404b829c8147037c0068aa508ea002c07280a301ae2bcc10380b51a520602051c015165e037c0728133053e028ca51413384b2078c58e813306b201bc59f4133829641c2051c0a301be2a9407281f3053a2c741db83c5167e0a245b540f5825a42d2076c13702964232058c1790161030e26480b9018503960b481e70266039402984c918a6064c00080b9089205e40464053826603d4332866b020e037c02984cf24a206bc1b980ec81eb05a409980af01ea079c03780df0f6a058c2fb86010cd202c44d881df179600543a2416380de05a409980af01ea079c3da816308d6014c26795cd09c1058e0378169026602bc07a81e70f6a19bc099810701be153c0ef80ec8267079c0728133004a5554040815520ee02c426e8b6882ab02e40398549047900c60b48030818756bc0bb8022817305a404c85088033006402984cf02ea079c00a81af011648548c1802280a711ac057816902c6000400485528033039409981e700a61524aaa801902ee02c406192ec8033039409995550a92079c0b481fb016205e42cf801880a705cc0b180e50266079c0b49555003205dc05885f701710066aaa8107158200640f3817b03f60554029813b028e3042029c67300a63b341b6832282e7039409981e702f205ccaaa82028267054c264904c81cb079c0b485ff03da03940a984c9033e058c3ba86731fae19b492783bd026623441c995b881cb23b407281f7804e03d20f6c5ff03ce05a4057817508d61dd41cd953522aa1bbc26791c5083601cc0464019820e01bc55d83d30f12079c083806f0ca2037c0b480190ed21ed407a81750a7a155433994f511be1f6c1d38ac715260b6c0fb8443156a2ae40848ab68033079c0838ac90032009408dc66b01d100660838ac902d2009c07a877501be2a4c0f38ac70ace006455b8367081e044408d8193158100660838ac903ce037c54982e1019e159c0b4802701ea0e9456383d306262b0400c8ab90dfe0d840fb9349081e216405681110fae16ec2e1833883cf02fc0b48103020e01bc06f81e715922ab45c08b47074a1a1417082e315f62b8c13994c3166e07b4404885512322c940f1911f248602b48e38b6a83db05a487e88e11a42446c51a85e90a92037416084b483cf02fc32881ed0bba1b2c4ea88d511be43f43ed8209157624545a481e70075082605680bf05b60b84171820515622acc2a88ab7123251e455c4205a1fa02b41d9817d0eba0f440e4803b15ca2bf4033855116722464593403b80760e3a0f6c65100be02fc5498a9f155e0b6c17082e3074e2a6454b8a9529862a747ff881329ea00942b082d11549056626481ec82ab0564091815481530b8c0548ab0840702c40fdc0990a1d00c60a9803083e7035c05190f8809717e40eb8752805b012c34f90c3025a42a2001c02d0005070e0e1800282c30584001415782ae000a0f6cf6d000503b6076800281b7036c00141df92f2000a01fc03f0005076e9cc8002806f00dc00140118022000a0ecc20f000505ae0b580028107020c00141d5a74e000a087c10f000507464b080028027004c00141398272000a081c103000503060608002839f4f9c00141cd8622000a0e0c72f000506f64c08002837710c400141b992ae000a0dbc845000506d643e8002836721bc001407f80fe000a0d8c7cb000506be4a6800283430ae4001419f8bb2000a0cdc60d000506662f58002832b1784001413b8276000a0c9d5d7000505d649c800282e317b4001416fa736000a05bc0b7000505b691b800282d3162c00141658b1a000a0a9c56b000504a63d080028243131400141198f56000a07fc7a5000503d62d9800281b316c400140d38b5a000a062c5a9000502be2b68002813b02745a440a78cde17dc2ff8754814b02040124095a2e6000a043c19b000501f67e1850120dd01ce31f80450c6d01b609e90c6809b52d424140438ace202c43d816e805b1344043401582ca000c00c947901b2070400085ad098a33fc0908015008601dc807802d0cee251407b404381be035c08c94330c5500b61f48077201e09cc1e2802c802b000c00c85ad098a33fc0b28725038216443ff8077002a0f149cc91510d621aa40364015a8f2000c0e0801903ea059444184c501be07ac00a802502a254bc34280d302a6010c03e401582ca000c00c947901b2048426281c10ffe03fc67f801502f21f844a2816500060064a3c80d90242131407f8cff002a05e43f0867701ed0066a3c801902ca000c3928121038201cc049804f009a01248b98169012a1ed408c829f107e) (q (ReplayFast.packedGroup 6 0x2dfc5638b2315c2143416d8b3529862c3a01ac16508d601940408121015e00d401f408182ca060c8ca88c08037194402f816500f20fdc000817501020464090846b001e02bc0ec896d00ae494406e8107003601245c08acb01be375c0448aae810301e41fb817502361ed202cc00f000227840ba811900f20fdc02b8107003601245658b8101be2abc03381b713162ce200dc057020e05d408c802d00f2037c04c80c5003601645648ae32582530c59b40598b0a01e41e98059152606dc4728b970f1e2ae433c94bc80b34b0487d81c107d22a7200dc07902ea046402b85850242003c01f80590df64eec17088e5152e006c57d405982ca05d408c812110da029a029caaf170215a42d7805916fe0d640338b38801f003c04081210006014c0328171019a54cc043408182ca048423580df00a605ac258407b91ca202c9bf80ad224d010655b8b1529862b42007c05700f601040078aae8083059403d8b6d00ae02040168ae5024211ac057818b00820ef43fd81e31ab6023c35b81111d8e2e04081851916fd0206357807880f7041c0b2812100ae0204560807b02061464563407b80f205d41708ab307ee2b243da82db156a01ec5cb80ab11c901ee55c80df037e01ea055c1b701be2a4a040c07902ea0b840288081152e033c0e0811915f502060b2812108d6020406e84b0810301e402880ab07ee015c0408679035d02ae892866b00ca25cc0b840a3a9862b6a03cc06f015601e405140b982862d12055c17500de04645a380b901562d2203cc01500f102e603c801500f201bc0cd80a383c22d1203cc06f0146048459483d700f22d24057813b0362037c5a38b45153e02e402b8519029236ec59f801b102902e606f8a9f00f22d2409d8b47015e06c45a280e501862cfc8f288dd0fb21ae4056817080f302bc0378121000202e402b81eb01be27840728abb153e2cfc03c8065032a07042b180ad12e620245a395bf224a2bb205cc06f0f12027405140ab820e037c55d81c1153d026e05c80868133026433e8a99156a0704588406783362abc0338b808133031c2c2878f11ca1a1416d81b71531023e0b287fb063900ee9ef803a80b705f402d405985c20162042c539017501fe013821480fb054c9e7407982423fca035c0270c31018e08c950e80b7045c0e3405982fe026a02ac3bd03fd013e01380c8809301241ef83d11691012655d83d31595011600581fb023a00f406c90ce80832db44a9851903a22dfa00bc129002602fc055800300fe005a014c029155d00de0dd87fe80672c2416d8b3e805701540228150801700dc0058037006600ac02b804f0092095c01b80330056015c02780990e9603cc024825904520102027c037029a13fc04740378066013c0bc803702ea055a027c033009e08a497c807900b208c40168f3880b300b48c0404f824200cc001805700de013c035882d230210b42e4860501ee1d6402081430a0614040fa90cd22b24edc1068ae0808301ac0a081430a0201f48228085201100ce031818d008207f4035850100ae24340199532808301ac06d81fd00b2016c7d1900901c2015c0478099008223fa070c06b03f6143c10f80418e9608a402090ca81b707f4090882c80d701ac7e9812101b63f5409b8fce81b7036c79c8fc9025a3f3a06dcee5027a3f3a035c17500d61a8c7ea406b89760594350869b1fb23f6c0fb810480ab08a4035402d835e04840578229005a3fcc02a860b00450156114802d012a068403a92f8805b04840d08055032200b202ac1210342015406d8fa90045036e0d785fb2601034e57982e1167d03160d082c3035d03065948149157502d6013896680931884024863a815702640458dfe8147041c55d409386d63f92048c09106d60d7c59a4091968a0d8c5944089a1fa0662040c585268a2b245498abb11120662039c5f702be18ec0b785b880db01b409e807280db01b40398145216d01ce0368f23026a3caa036c07301b201b2039c0d91e65019605781211f59018e0318f27026a3cb2031c145027a42f2024c5c503ae01ca022c2db159d00f606c80e501b2031401e80490116011401690172aaa01cc4ce87752705012606c803d0bee031408c886d0cd9011601e85f7126a0364052805702ee03f201ec0d90022267c0434009800200b40838049015e06847d68075244217dc00480da805b02ac0f840038056000c027817902c23ea40d0402b82ee143c001821f00160364008c011024603b2008c011026a03e4847401181ea4262005c0a3025a052c8614003800a04840488005012605dc07295af00061e5401780a103410016048809300160114017800501b200ac3ab87130eb2005406f8011018203bc06b93fd28664a72008c00b0126011406c800500561d640bc801102ee00f419a95af2a4e4ee4016404582ee000a01ec00500160364015875902f2024c0088159002a01bc43a87ff04ba078c071402b82ee05a400280e10016034c06c809302f2004400a809101be041c03780450c6603ec032847111a2249c017816901c2011431980650a1e1d2c015894301e203cc3a5803d02de1ffa01ec25704b208a433982810e960c8c399803c80570964287874b064605a407080450c66019413e80fb08e2154c12b80bf0e6608a48fc877f07ea00ac14080f3007b018c0408f9f1f9240dc26f83090079) (ReplayFast.packedGroup 6 0x1400383f7037a07d2004c0050012001c0068b7f0276005c0a080568013001c08c800109ae0022006c4d7000e000400681190013002c05a8008801b03a406f8001000e135c1e28011001e0014555810701b22b1c00280110b120b6c5878001000e135c1e2800f07a60094052807f007a003403d909b0f1e0504348805702aa4262007c07f001d004626b8007000204640318429001f002c004c17703f9001e08380df000200140128007155a2a4c555881311aa43f4004819b017e11dc54e4009800e2abc0038a9300020094556881311aa23849ef8a990be60fdc0ae82e11ffe2a5454b94c31539001e0008005004a00245648ac70cae204c46a88dd11be23843ec87db000e2b2cab785dd02b60b6c55a82e3004608240c34007800200940048ac91026237c3ed8005000e003c48c8ab6801f00140048001004a2b2440988dd0fb2195c563956f0bba0b6c55a83bd015a042c0e7400987a20004012856702fa17cc002800910aa215c87e880b11ae063cac08813003e2df45c08067017e059a004c001004a0b8400288cd05c600245be8afb0d0a2b8c08a8b3706b22c9489f80ad09ee07744048b8121fa02fc23b400985c623340008005004a195c40985dd02b6235405690fd00120d646df8057041243d457085511645002600080250cae1774056881311aa056c03482db05c60b841e880050012019c1028ad316022bac07f81cf0aa2094c0304009800243d459a8ae1022a2c3a003cab903362b1a002c1070e6603a406f80191526001c008800905c6221454a800529862a6c2898a9c800b037c00c8a930022003c08480048033001c00883f7001e01240048733000200941d2801b003a0b84435814f019e2b2402b83c5286609cc171912705362ac400c81e501b2206c005401d80360044004873306d600b4558913f01d1006e0038011054e00243998001004a13640f4806905c20dac1b380cf008244fc00d801d15c5001e39983f701be003c5578001004a0b84067800900922b2c01083c5002209cc4a582a705c60a6c57281e503c62c9c0d5836710ae0d3c40582b528ce044c5b69433000e161c02b881b1219001e000802501660e940928007034500860008025155e2e04029815b05c62c9c08889e515c90046008800f00121ccc1fb8001004a0b8406782db0ee200ac58984d903d22c041b380d515fd007e47090fd0ebe072401d401181be5642007c0090e66037c00f80112b220fdc0ae82e1001d004639980df003e00040128a9b00220e8442b88d71b662ab416d8a9907e20734074401f80121ccc17080cf003e0f1405b81cd025206cc1c581db0d6e008416d829b1602049c57f40218e660b84067801f039a0e2c1e281b300120fdc88f802a803f1ccc000802505c2033c004801f159200840138057276a2cdc4a0885710160ad408889e505c62b8a013c73305c2033c3b181cb166e04243424021803e1a1400f8b25159206ac42b880b28ce2dac0008025056a04441b3873305c2033c06f80a9164a0d9c3998001022a2cdc03b822700ae064c0ac807d245e4b1200fc7330002009417080cf0ace1d8c004881311be1f6c171899105b6007c01080230b5e2c5408a8ad08047000455881151571008616d8ab50b5e2bfa00fc01b02120a94567401b95a644fc580400f819e44fc54a40098002037c06b80ad004a0024007801f00360e942b3834f2b020d8440888df1b66008c0108107003a1dc2010c1071571006e06f801a801f000406f80d700120ef4010802705da1b1c908800f06d62a540d49590801f000406b83d1015a003c16d801d1531009e01083d10002037c06b8009077a02b454e8361001e00140d99590800b037c54e836100022abc0148589258231b40d3805711ce0de4420952d05c607e454a8005275500861e880010e66037c06b8009077a52dc01080ad004a0e942b3834f2b020b8c16d83611012204487e88e111be36cc0138ad316022cdc02a81b30ca22ce4a2680e727b604fc02b869b0089009e00080df01ae01dc1de94b700420bb436380971216009c57181151621009e00e8b130e7a31b2004c00101be035c0568025001200bc1e880270ace0d3cac082db06c20d9c4048b1515fe23841088115016e2c9a013c02f07a2002400080df01ae02b454d8367001e009c54e80b7155e0b6ca618a98804f059439980df015a00bc1e88a9b06ce003c3b08027033a004442b887b10aa43f400080d7004a36fc2898057155e004c094813b036a2a94035822b0976157c328804c805f02b406f8001004a007c016834f003500b61b38107156d003e2f98001004a0fec1a78857008e2ab2004c0df015a003c004801f8002035c05683f7004a0f2c00f81cd0046195c2ee801a8047041c564401f820e012200dc1071525003e06f83d100130b8c0008025152a2b441b3834e80030004007800880232a4c55581ab15350026090801b003e260c04a80090021007e0578121036206bc0458022803701940b8901f010e05c40d081af014201d434680bc801f05940578001024206c4235801f001e01943438425003606241c6802f0256167c046400f8242003c000865100be006e0b2812108d60804368400180360002007c4230bfe17dc05884f2800305d4090846b005a003c03c83f700ca000402c87b52896020401a818514720e6c02b8143032e))) (q (ReplayFast.packedGroup 4 0x2459f800d04322c5a006c06f000a2a7c5a383b3000e03fc0838abb001a0e248038011037208fc3a94011800e00341c49007017e015c002806f03362ca407f8001004a07148d385ef11aa4f7435b8d5b00e61d62006c0ff1cfa0bac09c400980de00140dd8b03168e2a7c05f80570336002458b80010ed500260028b2907aa0ecc3ae8001004a041c55d80c100e2161c086927f102a205c13688d71082016c9ee400780de00da002c005000e00241fb800d00222db4065833d0065004600380df00120034552800501de2c740838ac107ee000401281e901a60b6c1ac83651612028c597400d800e00140838001004a020c08781d50702015c006801100ba0b6c00b82e115662bac57381e9230e0d945664017800a001c06f81d52ba1004600380050dba020c0e180df02320004008804f0eb22abc042816c802305940038005038600040ea810f00ae020c1cf837f0ca21b7406f81070232040c25d83f7004a013c3ac804b010a04e402480d11596010c40a88f72a4d0036003800503aa03bc0974005820e00340028b7f0002009456380df15560b840f482db019e2c3c0088b2301260d6457094c31669004600282db161e0b8406780070ec204241fb8005158e037c0008025001a2aac17080cf16fe07a40048b69000e02443bc8ae0801b) (q (ReplayFast.packedGroup 3 0x2d140d6800500de002406f84d7001600540f7400b80de00140038001004a037c54f8107157601a45a384d70782003a004c06f000a002459f80070002009406f8107153e2aec0348b4701de2c5ca33880921fa513409f800a801301bc0038789000a000401280df020e2a7c55d8069168e020c08781d507020dfc02b82bb013a3ef4404400780de001c0028b49000a2d140048039037a2cfc58181d3162e041c0098abb00ae0b542108aed016e2ca2004c005168a00040128005168e195c0a38143167e015c02f8003006201b2003c00500de2d2405f800700a20022003c09f000d00260378005153e00040128b470cae) (ReplayFast.packedGroup 2 0x380050002009403780030012015c06f8a9f020e2aec0348b47023202e2004c06f000a000c06c80070002009406f8a9f020e2aec0348b470232030c59f81471689000e03780050012002c59f800d0992000c04d400d800a01bc02b80090171002e002806f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38917 : (runProg 6 (evenMask 217) (s38917,get4 s38917 0) p38917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h72 h76 h80 h92 h99 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R Z7530 u64 64),(R u1 Z3 1)⟩,⟨Z953,Z4466,Z953,Z953⟩,⟨(R (R Z1654 u88 88) u92 92),Z5292,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2554 113),Z6396,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z139 u99 99),Z3675,(R (R Z7726 u64 64) u92 92),(R Z139 u99 99)⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨Z1947,(R Z5471 u100 100),Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R Z6586 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z429,(R (R Z3992 u8 8) u72 72),Z429,Z429⟩,⟨Z1316,(R (R Z4814 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u44 Z2198 44),Z5962,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3009,(R Z6817 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4218,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,(R Z7169 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z7579 u92 92) u99 99),(R u65 Z24 65)⟩,⟨Z984,(R Z4515 u100 100),Z984,Z984⟩,⟨Z1737,Z5324,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7746,(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4758 u8 8) u72 72) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,Z5596,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6622,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1356 u92 92),(R (R Z4833 u8 8) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2253 44),Z6010,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3043,(R Z6850 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R Z746 u16 16),(R Z4275 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),Z5108,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2446 44),Z6212,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3293,(R Z7259 u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z7602 u99 99),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),(R Z4568 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1820 44),(R Z5376 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z6518 u92 92),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩⟩,⟨⟨(R Z273 u8 8),Z3847,(R Z7784 u99 99),(R Z273 u8 8)⟩,⟨Z1192,(R (R Z4777 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u56 Z2044 56),Z5700,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2962,Z6680,Z2962,Z2962⟩⟩,⟨⟨Z524,(R (R Z4032 u8 8) u72 72),Z524,Z524⟩,⟨Z1383,(R (R Z4853 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6048,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3067,(R Z6950 u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4362,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5198 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),Z6256,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3318,(R Z7351 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R Z7696 u64 64) u92 92),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),Z4656,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z1836 44),Z5416,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨Z317,Z3880,(R Z7842 u64 64),Z317⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4796 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,(R Z5768 u100 100),Z2156,Z2156⟩,⟨Z2986,Z6766,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z546 76),(R Z4151 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1420,(R (R Z4874 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u45 Z2335 45),Z6094,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7035 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4410,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5229,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z6358 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z7492 u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R (R Z7538 u64 64) u99 99),(R u1 Z8 1)⟩,⟨Z959,Z4478,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6408 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3729,(R Z7730 u92 92),(R Z164 u8 8)⟩,⟨Z1105,Z4723,Z1105,Z1105⟩,⟨Z1953,Z5492,Z1953,Z1953⟩,⟨Z2831,(R Z6594 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3997 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R (R Z4819 u8 8) u72 72),Z1323,Z1323⟩,⟨(R (R Z2236 u99 99) u108 108),Z5978,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3028,(R Z6833 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4230,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5070,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z7206 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7584 u92 92),(R u65 Z28 65)⟩,⟨Z989,Z4526,Z989,Z989⟩,⟨(R Z1759 u100 100),(R Z5330 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6446 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R Z7758 u64 64),(R u65 Z233 65)⟩,⟨(R u24 Z1149 24),(R (R Z4763 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2013 103),(R Z5614 u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4016 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1360,(R (R Z4838 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u44 Z2263 44),Z6018,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3047,Z6857,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z755 80),Z4314,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5135,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z6222,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3300,Z7285,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7611 u64 64),(R u65 Z62 65)⟩,⟨Z1005,(R Z4587 u100 100),Z1005,Z1005⟩,⟨Z1824,(R Z5381 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6525 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z3856,(R (R Z7793 u64 64) u99 99),Z290⟩,⟨(R Z1197 u88 88),(R (R Z4782 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5712 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z6684,Z2970,Z2970⟩⟩,⟨⟨Z531,(R (R Z4043 u8 8) u72 72),Z531,Z531⟩,⟨Z1404,(R (R Z4858 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z6060 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3079,(R Z6970 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4370,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,Z5205,Z1552,Z1552⟩,⟨(R u113 Z2508 113),Z6270,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z7361 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R (R Z7701 u92 92) u99 99),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),Z5434,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3885,(R Z7847 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R Z5787 u100 100),Z2180,Z2180⟩,⟨Z2990,(R Z6795 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,⟨Z1428,(R (R Z4886 u8 8) u72 72),Z1428,Z1428⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R Z7084 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z923,Z4423,Z923,Z923⟩,⟨(R u93 Z1590 93),Z5238,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z6366 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,Z7498,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z7544,(R u1 Z14 1)⟩,⟨Z969,Z4494,Z969,Z969⟩,⟨Z1712,Z5311,Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z6416 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3735,(R Z7736 u99 99),(R u76 Z175 76)⟩,⟨Z1114,Z4731,Z1114,Z1114⟩,⟨Z1962,(R Z5522 u100 100),Z1962,Z1962⟩,⟨(R u56 Z2841 56),(R (R Z6600 u64 64) u99 99),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z459,(R (R Z4003 u8 8) u72 72),Z459,Z459⟩,⟨Z1332,(R (R Z4824 u8 8) u72 72),Z1332,Z1332⟩,⟨(R (R Z2240 u99 99) u108 108),Z5990,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3032,(R Z6837 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R Z695 u16 16),Z4246,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5079,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6184,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,Z7217,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7588 u99 99),Z35⟩,⟨Z993,Z4550,Z993,Z993⟩,⟨Z1763,Z5356,Z1763,Z1763⟩,⟨Z2652,(R (R Z6498 u92 92) u99 99),Z2652,Z2652⟩⟩,⟨⟨Z264,Z3794,(R Z7767 u64 64),Z264⟩,⟨(R u24 Z1158 24),(R (R Z4768 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5653 u100 100),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4024 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1366,(R (R Z4843 u8 8) u72 72),Z1366,Z1366⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6025 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3051,Z6876,Z3051,Z3051⟩⟩,⟨⟨Z776,(R Z4332 u100 100),Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5150 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2481 80),(R Z6232 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3309,Z7310,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7627,(R u65 Z66 65)⟩,⟨Z1009,Z4600,Z1009,Z1009⟩,⟨Z1828,Z5388,Z1828,Z1828⟩,⟨Z2734,(R (R Z6532 u64 64) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),Z3866,Z7805,(R Z294 u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z4786 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2122 109),Z5735,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,(R Z6698 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4048 u8 8) u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1409 u92 92),(R (R (R Z4863 u8 8) u72 72) u100 100),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u108 108),Z6993,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4380,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5210,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z7706 u92 92),(R u1 Z103 1)⟩,⟨Z1065,Z4676,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5444 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u120 120),(R Z6567 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3980 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z5842,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z6808,Z2994,Z2994⟩⟩,⟨⟨Z564,Z4194,Z564,Z564⟩,⟨(R Z1437 u12 12),(R (R Z4891 u8 8) u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2360 109),(R Z6128 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),(R Z7094 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z931,Z4435,Z931,Z931⟩,⟨(R u93 Z1594 93),Z5245,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3380,(R (R Z7513 u92 92) u99 99),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R Z7560 u64 64),(R u65 Z20 65)⟩,⟨Z979,Z4507,Z979,Z979⟩,⟨Z1733,(R Z5317 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7742,(R u1 Z195 1)⟩,⟨Z1140,(R (R Z4754 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1968,(R Z5544 u100 100),Z1968,Z1968⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6612,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z477,(R (R Z4007 u8 8) u72 72),Z477,Z477⟩,⟨Z1351,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1351,Z1351⟩,⟨(R u44 Z2245 44),Z5998,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3037,Z6842,Z3037,Z3037⟩⟩,⟨⟨Z715,Z4261,Z715,Z715⟩,⟨(R u93 Z1497 93),Z5093,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6196,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3260,(R (R Z7247 u64 64) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7597 u99 99),(R u1 Z39 1)⟩,⟨Z997,(R Z4556 u100 100),Z997,Z997⟩,⟨(R Z1788 u39 39),Z5362,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2676 u120 120),(R Z6510 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z269 u8 8),Z3818,(R Z7773 u99 99),(R Z269 u8 8)⟩,⟨Z1165,(R (R Z4772 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5671 u100 100),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2952,(R Z6672 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z504,(R (R Z4028 u8 8) u72 72),Z504,Z504⟩,⟨Z1376,(R (R Z4848 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z6030,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3060 44),Z6887,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z813 80),Z4346,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1529 93),Z5176,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),Z6244,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3314 u120 120),Z7318,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7631 u64 64),(R u65 Z70 65)⟩,⟨Z1031,Z4619,Z1031,Z1031⟩,⟨(R u44 Z1832 44),Z5405,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2749 56),Z6540,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z298,Z3875,(R Z7811 u64 64),Z298⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4790 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2140 44),Z5746,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2982,(R Z6747 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z542 76),Z4136,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1414,(R (R Z4869 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7013,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z904,Z4388,Z904,Z904⟩,⟨(R u29 Z1566 29),Z5223,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6288,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7391 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7710 u92 92),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4688,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨Z2787,(R Z6578 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3986 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z4810 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2189,Z5898,Z2189,Z2189⟩,⟨Z2998,Z6813,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4210,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1469 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z6138,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3198,(R Z7136 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z936,Z4452,Z936,Z936⟩,⟨(R u24 Z1617 24),Z5261,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3405,(R Z7520 u92 92),Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R Z7531 u99 99),(R u1 Z4 1)⟩,⟨Z954,Z4467,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6398 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3677,(R Z7727 u92 92),Z141⟩,⟨(R u24 Z1096 24),Z4704,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1948,Z5474,Z1948,Z1948⟩,⟨Z2828,(R Z6588 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3994 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R Z4815 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u44 Z2199 44),Z5966,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3018,(R Z6829 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4219,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5057,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,(R Z7172 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7580 u92 92),(R u65 Z25 65)⟩,⟨Z985,(R Z4516 u100 100),Z985,Z985⟩,⟨Z1755,Z5325,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7747 u64 64),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z4759 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1975,(R Z5598 u100 100),Z1975,Z1975⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6624,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4013 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1357 u92 92),(R (R Z4835 u8 8) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2254 44),Z6012,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3044,(R Z6851 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z747 u16 16),(R Z4276 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5113,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6214,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R (R Z7264 u64 64) u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R Z7603 u99 99),(R u1 Z44 1)⟩,⟨(R u24 Z1002 24),(R Z4579 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,(R Z5377 u100 100),Z1821,Z1821⟩,⟨Z2681,(R Z6520 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z281,Z3848,(R (R Z7786 u64 64) u99 99),Z281⟩,⟨Z1193,(R (R Z4778 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u56 Z2047 56),(R Z5708 u100 100),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2964,Z6681,Z2964,Z2964⟩⟩,⟨⟨Z525,(R (R Z4038 u8 8) u72 72),Z525,Z525⟩,⟨Z1386,(R (R Z4854 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u109 Z2319 109),Z6050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3068 44),Z6954,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4364,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1534 93),Z5199,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R Z6258 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R (R Z7352 u64 64) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R (R Z7697 u92 92) u99 99),(R u1 Z90 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4662,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1837,Z5417,Z1837,Z1837⟩,⟨Z2770,Z6554,Z2770,Z2770⟩⟩,⟨⟨(R Z321 u8 8),Z3881,Z7844,(R Z321 u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4797 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2170,(R Z5776 u100 100),Z2170,Z2170⟩,⟨Z2987,(R Z6770 u99 99),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z547 76),(R Z4152 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1422,(R (R Z4875 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u45 Z2336 45),(R Z6098 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7039,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R u93 Z1581 93),Z5233,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z6360 u92 92),Z2522,Z2522⟩,⟨Z3353,Z7493,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7540,(R u1 Z9 1)⟩,⟨Z960,Z4479,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5302,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u12 12),Z3730,(R (R Z7731 u64 64) u92 92),(R Z165 u12 12)⟩,⟨(R u24 Z1107 24),Z4726,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1956,Z5493,Z1956,Z1956⟩,⟨(R u103 Z2832 103),(R Z6596 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3998 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z4820 u8 8) u72 72),Z1327,Z1327⟩,⟨(R (R Z2237 u99 99) u108 108),Z5980,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3029,(R Z6834 u92 92),Z3029,Z3029⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5073,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),Z7207,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7585 u92 92),(R u65 Z29 65)⟩,⟨(R u24 Z990 24),Z4531,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1760 u100 100),(R Z5342 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2628,(R Z6448 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3773,Z7761,Z244⟩,⟨(R u24 Z1151 24),(R (R Z4765 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2019 103),(R Z5616 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4021 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1362,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1362,Z1362⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6020,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3048,Z6858,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z756 80),Z4316,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),(R Z5138 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6224,Z2475,Z2475⟩,⟨Z3302,(R Z7291 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7622 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1006 24),(R Z4588 u100 100),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,Z5383,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z6526 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z3857,(R (R Z7795 u64 64) u99 99),Z291⟩,⟨(R Z1198 u88 88),(R (R Z4783 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5714 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2971,(R Z6688 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4045 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1406,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R (R Z6983 u92 92) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4371,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6272,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z7362 u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R Z7702 u92 92) u99 99),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4670,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5436,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z6562,Z2780,Z2780⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3886,(R Z7848 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1266 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,Z5799,Z2182,Z2182⟩,⟨Z2991,Z6798,Z2991,Z2991⟩⟩,⟨⟨Z556,Z4172,Z556,Z556⟩,⟨Z1431,(R (R Z4887 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u109 Z2356 109),Z6115,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),(R Z7086 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4427,Z924,Z924⟩,⟨(R u93 Z1591 93),Z5240,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6368 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z7499,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R Z7545 u64 64),(R u1 Z16 1)⟩,⟨Z970,Z4496,Z970,Z970⟩,⟨Z1723,Z5313,Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3739,(R Z7738 u99 99),(R u76 Z181 76)⟩,⟨Z1128,(R (R Z4751 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨(R u56 Z2843 56),Z6606,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z465,(R (R Z4004 u8 8) u72 72),Z465,Z465⟩,⟨Z1341,(R (R Z4825 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2241 u99 99),Z5992,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3033,(R (R Z6838 u64 64) u92 92),Z3033,Z3033⟩⟩,⟨⟨Z696,Z4250,Z696,Z696⟩,⟨(R u93 Z1494 93),Z5082,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R Z6190 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,Z7225,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7589,(R u1 Z36 1)⟩,⟨(R u24 Z994 24),Z4551,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1773,Z5357,Z1773,Z1773⟩,⟨Z2663,(R (R Z6500 u92 92) u99 99),Z2663,Z2663⟩⟩,⟨⟨Z265,Z3797,(R Z7768 u64 64),Z265⟩,⟨Z1160,(R (R Z4769 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5656,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4025 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1368,(R (R Z4844 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R Z6026 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R Z6877 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4334,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5154 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u108 108),Z6238,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3311 u120 120),(R Z7311 u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7628,(R u65 Z67 65)⟩,⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R u44 Z1829 44),Z5389,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2736 56),(R Z6534 u99 99),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z7807 u64 64),(R Z295 u72 72)⟩,⟨(R u24 Z1203 24),(R (R Z4787 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),Z5737,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2976,(R Z6708 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,⟨(R Z1410 u92 92),(R (R (R Z4865 u8 8) u72 72) u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2328 109),Z6078,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7008 u64 64) u99 99),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4382 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5211,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7376 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7707 u92 92),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4682,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5447,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2784 u120 120),(R Z6568 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z343,(R (R Z3982 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z5851,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2995,(R Z6809 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4198,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1438 u12 12),(R (R Z4892 u8 8) u72 72),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2361 109),Z6130,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z7106 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z932,Z4442,Z932,Z932⟩,⟨(R u93 Z1595 93),Z5255,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z7514 u92 92),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7563 u64 64),(R u65 Z21 65)⟩,⟨Z980,Z4510,Z980,Z980⟩,⟨Z1734,Z5318,Z1734,Z1734⟩,⟨(R u49 Z2591 49),Z6430,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,Z7743,(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),(R (R Z4755 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,(R Z5545 u100 100),Z1969,Z1969⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6616,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z478,(R (R (R Z4009 u8 8) u72 72) u100 100),Z478,Z478⟩,⟨Z1353,(R (R Z4829 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u44 Z2247 44),Z6000,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3038,Z6846,Z3038,Z3038⟩⟩,⟨⟨Z722,Z4265,Z722,Z722⟩,⟨(R u93 Z1498 93),Z5095,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R Z6198 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3261,(R Z7248 u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z7599 u99 99),(R u1 Z40 1)⟩,⟨Z998,(R Z4564 u100 100),Z998,Z998⟩,⟨Z1789,(R Z5363 u100 100),Z1789,Z1789⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6512 u92 92),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R Z7774 u99 99),(R Z270 u8 8)⟩,⟨Z1186,(R (R Z4773 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2030,Z5690,Z2030,Z2030⟩,⟨Z2953,Z6673,Z2953,Z2953⟩⟩,⟨⟨Z505,(R (R Z4029 u8 8) u72 72),Z505,Z505⟩,⟨Z1380,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,Z6903,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4347,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1530 93),Z5193,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),(R Z6250 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3315 u120 120),(R Z7319 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R (R Z7688 u92 92) u99 99),(R u65 Z71 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4620,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u44 Z1833 44),Z5406,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2750 56),Z6546,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3876,(R Z7816 u64 64),(R Z299 u72 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4792 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2150 44),Z5752,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2983,Z6751,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z543 76),Z4138,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1415,(R (R Z4870 u8 8) u72 72),Z1415,Z1415⟩,⟨(R u45 Z2332 45),Z6086,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z7029,Z3105,Z3105⟩⟩,⟨⟨Z905,Z4394,Z905,Z905⟩,⟨(R u29 Z1567 29),Z5224,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z6292 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R Z7394 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R (R Z7711 u64 64) u92 92),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5464 u100 100),Z1940,Z1940⟩,⟨(R u56 Z2789 56),(R Z6580 u99 99),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3988 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,(R (R Z4811 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2191 44),Z5954,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2999,Z6814,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4214 u100 100),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1477 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6146,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3201,(R (R Z7144 u64 64) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z941,Z4458,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z5262,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6391,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3413,(R (R Z7521 u64 64) u92 92),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R Z7533 u99 99),(R u1 Z5 1)⟩,⟨Z957,(R Z4474 u100 100),Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6400 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3725,(R Z7728 u92 92),(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1099 24),Z4706,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1950,Z5479,Z1950,Z1950⟩,⟨(R u103 Z2829 103),(R Z6590 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3995 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1321,Z1321⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z3023,(R (R Z6830 u92 92) u99 99),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4220,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5058,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6158,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,Z7174,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7582 u92 92),(R u65 Z26 65)⟩,⟨Z986,Z4518,Z986,Z986⟩,⟨Z1756,Z5326,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6442,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7754,(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R (R Z4761 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2007 103),(R Z5608 u100 100),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2893,(R Z6626 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z491,(R (R Z4014 u8 8) u72 72),Z491,Z491⟩,⟨Z1358,(R (R Z4836 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u44 Z2256 44),Z6014,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3045,(R Z6853 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R Z748 u16 16),Z4288,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5114,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6216,Z2469,Z2469⟩,⟨Z3296,Z7269,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R (R Z7604 u64 64) u99 99),(R u1 Z45 1)⟩,⟨Z1003,(R Z4583 u100 100),Z1003,Z1003⟩,⟨Z1822,(R Z5379 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6522 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z3854,(R Z7789 u99 99),Z282⟩,⟨(R Z1195 u88 88),(R (R Z4779 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2058 103),(R Z5710 u100 100),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩,⟨⟨Z529,(R (R Z4039 u8 8) u72 72),Z529,Z529⟩,⟨Z1401,(R (R Z4856 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6052,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3072 44),(R Z6958 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4366,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5201,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z6260 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z7353 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7699 u92 92) u99 99),(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4664,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u44 Z1838 44),(R Z5421 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2777,Z6556,Z2777,Z2777⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3882,(R Z7845 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4798 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2171,(R Z5777 u100 100),Z2171,Z2171⟩,⟨Z2988,(R Z6778 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z548 76),Z4155,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1424,(R (R Z4883 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R Z6100 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7054,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,Z4418,Z921,Z921⟩,⟨(R u93 Z1582 93),Z5234,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,Z7495,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3454,Z7542,(R u1 Z11 1)⟩,⟨Z967,Z4486,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6412,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3732,(R Z7733 u99 99),(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1108 24),Z4727,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1957,Z5498,Z1957,Z1957⟩,⟨(R u103 Z2833 103),(R (R Z6598 u64 64) u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3999 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1329,(R (R Z4821 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2238 u108 108),(R Z5986 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3030,(R Z6835 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R Z693 u16 16),Z4242,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),Z5076,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6180,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),Z7210,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7586 u92 92),(R u65 Z31 65)⟩,⟨Z991,Z4543,Z991,Z991⟩,⟨(R Z1761 u100 100),Z5343,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2645 56),(R Z6494 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z247,Z3787,(R Z7762 u64 64),Z247⟩,⟨(R u24 Z1154 24),(R (R Z4766 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2023 103),Z5623,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4022 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1363,(R (R Z4840 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6022,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3049,(R Z6862 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z757 80),Z4318,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),Z5141,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6228,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3303,Z7307,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,Z7625,(R u65 Z64 65)⟩,⟨(R u24 Z1007 24),Z4594,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1826 44),Z5384,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2720 113),(R Z6528 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3860,(R (R Z7796 u64 64) u99 99),Z292⟩,⟨(R Z1199 u88 88),(R (R Z4784 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5715 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2972,Z6690,Z2972,Z2972⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4046 u8 8) u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1407 u92 92),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6066 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3083,(R Z6989 u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4374,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5207,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6274,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z7364 u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7703 u92 92) u99 99),(R u1 Z101 1)⟩,⟨(R u29 Z1056 29),Z4671,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),Z5440,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2781 u120 120),Z6564,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z340,(R (R Z3978 u8 8) u72 72),Z7849,Z340⟩,⟨(R u93 Z1281 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z5840,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6805 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z557,Z4186,Z557,Z557⟩,⟨(R Z1434 u12 12),(R (R Z4888 u8 8) u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z7089,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z926,(R Z4430 u100 100),Z926,Z926⟩,⟨(R u93 Z1592 93),Z5241,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6378,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R Z7500 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R Z7556 u64 64),(R u1 Z18 1)⟩,⟨Z971,Z4502,Z971,Z971⟩,⟨Z1729,Z5314,Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3741,(R Z7739 u99 99),(R (R Z190 u72 72) u100 100)⟩,⟨Z1138,(R (R Z4752 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1966,Z5529,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6608,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z466,(R (R Z4005 u8 8) u72 72),Z466,Z466⟩,⟨Z1342,(R (R Z4826 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u44 Z2243 44),(R Z5994 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,(R Z6839 u99 99),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z708 80),Z4254,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z5087,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z6192 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3258,(R Z7238 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7593,(R u1 Z37 1)⟩,⟨(R u24 Z995 24),(R Z4553 u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1786 u39 39),Z5360,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2669,(R Z6502 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z267,Z3799,(R Z7770 u99 99),Z267⟩,⟨Z1161,(R (R Z4770 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u103 Z2027 103),(R Z5666 u100 100),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,Z6666,Z2942,Z2942⟩⟩,⟨⟨Z502,(R (R Z4026 u8 8) u72 72),Z502,Z502⟩,⟨Z1369,(R (R Z4846 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R Z6027 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3055 44),(R Z6880 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4336,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5155 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6240,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3312 u120 120),Z7312,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7629 u64 64),(R u65 Z68 65)⟩,⟨Z1019,Z4615,Z1019,Z1019⟩,⟨Z1830,Z5397,Z1830,Z1830⟩,⟨(R u56 Z2745 56),(R Z6536 u99 99),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,Z7809,(R Z296 u72 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4788 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2133,Z5740,Z2133,Z2133⟩,⟨Z2978,(R Z6712 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z539 76),Z4130,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1411 u92 92),(R (R (R Z4866 u8 8) u72 72) u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨(R (R Z3102 u92 92) u108 108),Z7010,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z883,(R Z4384 u100 100),Z883,Z883⟩,⟨(R u29 Z1564 29),Z5219,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3329,(R Z7387 u64 64),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7708 u92 92),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4683,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z5454 u100 100),Z1924,Z1924⟩,⟨Z2785,(R Z6570 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z3983 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z5861,Z2187,Z2187⟩,⟨Z2996,Z6810,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z593 76),Z4202,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1439 u12 12),(R (R Z4893 u8 8) u72 72),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2362 109),(R Z6134 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3195,(R Z7125 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z933,Z4447,Z933,Z933⟩,⟨Z1604,(R Z5258 u100 100),Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3384,(R Z7516 u92 92),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7565 u64 64),(R u65 Z22 65)⟩,⟨Z981,(R Z4513 u100 100),Z981,Z981⟩,⟨Z1735,Z5320,Z1735,Z1735⟩,⟨Z2600,Z6432,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z201 1),Z3761,Z7744,(R u1 Z201 1)⟩,⟨(R Z1143 u88 88),(R (R Z4756 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,(R Z5588 u100 100),Z1971,Z1971⟩,⟨(R u56 Z2852 56),Z6618,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4010 u8 8) u72 72) u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1354 u92 92),(R (R Z4831 u8 8) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2248 44),Z6006,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3041,(R Z6847 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z724,(R Z4273 u100 100),Z724,Z724⟩,⟨(R u93 Z1499 93),Z5103,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6200 u99 99),Z2435,Z2435⟩,⟨Z3263,Z7249,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7600 u99 99),(R u1 Z41 1)⟩,⟨Z999,(R Z4565 u100 100),Z999,Z999⟩,⟨(R Z1791 u39 39),(R Z5373 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u100 100),(R Z6514 u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R Z271 u8 8),Z3830,(R (R Z7775 u64 64) u99 99),(R Z271 u8 8)⟩,⟨Z1187,(R (R (R Z4774 u8 8) u72 72) u100 100),Z1187,Z1187⟩,⟨Z2041,Z5695,Z2041,Z2041⟩,⟨Z2958,Z6674,Z2958,Z2958⟩⟩,⟨⟨Z510,(R (R Z4030 u8 8) u72 72),Z510,Z510⟩,⟨Z1381,(R (R Z4850 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6035,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3062 44),Z6918,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4350,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1531 93),Z5194,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R Z6252 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3316 u120 120),(R Z7323 u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R Z7689 u92 92),Z87⟩,⟨(R (R Z1037 u88 88) u92 92),Z4651,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1834,Z5407,Z1834,Z1834⟩,⟨Z2754,Z6548,Z2754,Z2754⟩⟩,⟨⟨Z300,Z3878,Z7835,Z300⟩,⟨(R u24 Z1212 24),(R (R Z4793 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2151 44),(R Z5754 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,(R Z6753 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z544 76),Z4142,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1417,(R (R Z4871 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u45 Z2333 45),Z6090,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7030 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z906,Z4399,Z906,Z906⟩,⟨(R u29 Z1568 29),Z5226,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,(R Z7396 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R (R Z7722 u64 64) u92 92),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z4698,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,(R Z5466 u100 100),Z1943,Z1943⟩,⟨(R u56 Z2796 56),(R Z6582 u99 99),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z406,(R (R Z3990 u8 8) u72 72),Z406,Z406⟩,⟨Z1310,(R (R Z4812 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u44 Z2193 44),Z5956,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3005,Z6815,Z3005,Z3005⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4215 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3202,Z7165,Z3202,Z3202⟩⟩,⟨⟨Z943,Z4462,Z943,Z943⟩,⟨(R u80 Z1642 80),Z5267,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,(R Z7522 u99 99),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R Z7537 u99 99),(R u1 Z7 1)⟩,⟨Z958,(R Z4476 u100 100),Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5297,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6406 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3726,(R (R Z7729 u64 64) u92 92),(R (R Z163 u8 8) u12 12)⟩,⟨Z1101,Z4722,Z1101,Z1101⟩,⟨Z1951,Z5488,Z1951,Z1951⟩,⟨(R u103 Z2830 103),(R Z6592 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3996 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,(R (R Z4817 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2231,Z5976,Z2231,Z2231⟩,⟨Z3026,(R Z6831 u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4226,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5059,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6170,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z7202,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7583 u92 92),(R u65 Z27 65)⟩,⟨Z988,Z4519,Z988,Z988⟩,⟨Z1757,Z5328,Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7756,(R u65 Z232 65)⟩,⟨Z1148,(R (R Z4762 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u103 Z2012 103),(R Z5611 u100 100),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2895 49),(R Z6628 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z492,(R (R Z4015 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1359 u92 92),(R (R Z4837 u8 8) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2259 44),Z6016,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3046,(R (R Z6855 u64 64) u99 99),Z3046,Z3046⟩⟩,⟨⟨Z750,Z4292,Z750,Z750⟩,⟨(R u29 Z1504 29),Z5125,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),Z6218,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3297,(R Z7282 u64 64),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z61,Z3585,Z7610,Z61⟩,⟨Z1004,(R Z4584 u100 100),Z1004,Z1004⟩,⟨(R u44 Z1823 44),(R Z5380 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),(R Z6524 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3855,(R (R Z7790 u64 64) u99 99),Z283⟩,⟨(R Z1196 u88 88),(R (R Z4781 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R Z5711 u100 100),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z2969,Z6683,Z2969,Z2969⟩⟩,⟨⟨Z530,(R (R Z4042 u8 8) u72 72),Z530,Z530⟩,⟨Z1402,(R (R Z4857 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u109 Z2321 109),(R Z6058 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R Z6962 u99 99),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4367,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5202,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6262,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R Z7700 u92 92) u99 99),(R u1 Z92 1)⟩,⟨Z1042,Z4666,Z1042,Z1042⟩,⟨Z1871,(R Z5433 u100 100),Z1871,Z1871⟩,⟨Z2778,Z6558,Z2778,Z2778⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3883,Z7846,(R (R Z323 u8 8) u39 39)⟩,⟨Z1254,(R (R Z4799 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2179,(R Z5786 u100 100),Z2179,Z2179⟩,⟨Z2989,Z6793,Z2989,Z2989⟩⟩,⟨⟨Z551,Z4162,Z551,Z551⟩,⟨Z1426,(R (R Z4884 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2338 45),Z6113,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7082,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u93 Z1583 93),(R Z5237 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6364,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7497,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7543,(R u1 Z12 1)⟩,⟨Z968,Z4491,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6414 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3733,(R Z7735 u99 99),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1111 24),Z4730,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1961,Z5514,Z1961,Z1961⟩,⟨(R Z2835 u120 120),(R (R Z6599 u64 64) u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4002 u8 8) u72 72),Z455,Z455⟩,⟨Z1330,(R (R Z4823 u8 8) u72 72),Z1330,Z1330⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5988 u92 92),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3031,(R Z6836 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R Z694 u16 16),Z4243,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5078 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6182,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),(R Z7216 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R (R Z7587 u64 64) u92 92),(R u65 Z34 65)⟩,⟨Z992,Z4547,Z992,Z992⟩,⟨(R Z1762 u100 100),(R Z5353 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2646 56),(R Z6496 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z255,Z3793,(R Z7765 u64 64),Z255⟩,⟨(R u24 Z1155 24),(R (R Z4767 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5635,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4023 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1365,(R (R Z4842 u8 8) u72 72),Z1365,Z1365⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6024,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3050,(R Z6873 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z758 80),Z4322,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1508 29),(R Z5148 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2477 80),(R Z6230 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3306,(R Z7309 u92 92),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7626 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z1008 24),Z4599,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1827 44),Z5385,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2731,(R (R Z6530 u64 64) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z293,Z3861,Z7803,Z293⟩,⟨Z1200,(R (R Z4785 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z5716 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z6696,Z2973,Z2973⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4047 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1408 u92 92),(R (R (R Z4862 u8 8) u72 72) u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6068 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3089,(R (R Z6991 u64 64) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4375,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6276,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R (R Z7369 u64 64) u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R (R (R Z7704 u64 64) u92 92) u99 99),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4672,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z5441,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2782 u120 120),(R Z6566 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z3979 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z4803 u8 8) u72 72) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z5841,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,(R Z6807 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z558,Z4190,Z558,Z558⟩,⟨(R Z1436 u12 12),(R (R Z4889 u8 8) u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2358 109),(R Z6126 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z7092,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,(R Z4432 u100 100),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5244,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6380,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R Z7512 u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7559,(R u65 Z19 65)⟩,⟨Z972,Z4506,Z972,Z972⟩,⟨Z1730,Z5315,Z1730,Z1730⟩,⟨(R u49 Z2589 49),Z6426,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z194,Z3756,(R (R Z7740 u64 64) u99 99),Z194⟩,⟨Z1139,(R (R Z4753 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1967,Z5531,Z1967,Z1967⟩,⟨(R u56 Z2846 56),Z6610,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z476,(R (R Z4006 u8 8) u72 72),Z476,Z476⟩,⟨Z1343,(R (R Z4827 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u44 Z2244 44),(R Z5996 u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3035,Z6840,Z3035,Z3035⟩⟩,⟨⟨Z714,Z4256,Z714,Z714⟩,⟨(R u93 Z1496 93),(R Z5092 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6194,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3259,(R Z7246 u92 92),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7596 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z996 24),(R Z4555 u100 100),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1787 u39 39),Z5361,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z6504 u92 92),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩⟩,⟨⟨(R Z268 u8 8),Z3800,(R Z7771 u99 99),(R Z268 u8 8)⟩,⟨Z1164,(R (R Z4771 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5669 u100 100),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z503,(R (R Z4027 u8 8) u72 72),Z503,Z503⟩,⟨Z1370,(R (R Z4847 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6028 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3056,(R Z6882 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4342,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1528 93),Z5162,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z6242,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3313,Z7314,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7630,(R u65 Z69 65)⟩,⟨Z1025,Z4618,Z1025,Z1025⟩,⟨Z1831,Z5401,Z1831,Z1831⟩,⟨(R u56 Z2748 56),Z6538,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3874,Z7810,(R Z297 u72 72)⟩,⟨(R u24 Z1206 24),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨Z2979,(R Z6730 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z541 76),Z4134,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1412,(R (R (R Z4867 u8 8) u72 72) u100 100),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6082,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7011,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6286,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7390,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7709 u92 92),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5457,Z1936,Z1936⟩,⟨(R Z2786 u120 120),(R Z6572 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z3984 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),Z5868,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6812,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4206,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1468 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R Z6136 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3196,(R (R Z7127 u64 64) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6388,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R Z7519 u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7578 u92 92),(R u65 Z23 65)⟩,⟨Z983,(R Z4514 u100 100),Z983,Z983⟩,⟨Z1736,Z5321,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,Z7745,(R u1 Z206 1)⟩,⟨(R Z1144 u88 88),(R (R Z4757 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6620,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4011 u8 8) u72 72) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1355 u92 92),(R (R Z4832 u8 8) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2250 44),Z6008,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3042,(R Z6848 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R Z745 u16 16),(R Z4274 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5106,Z1500,Z1500⟩,⟨(R u44 Z2440 44),Z6210,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3291,(R Z7256 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R Z7601 u99 99),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),(R Z4566 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1819,(R Z5375 u100 100),Z1819,Z1819⟩,⟨(R (R Z2679 u100 100) u120 120),(R Z6516 u92 92),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩⟩,⟨⟨Z272,Z3843,(R Z7782 u99 99),Z272⟩,⟨Z1190,(R (R Z4775 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u56 Z2042 56),Z5697,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2959,Z6676,Z2959,Z2959⟩⟩,⟨⟨Z512,(R (R Z4031 u8 8) u72 72),Z512,Z512⟩,⟨Z1382,(R (R Z4852 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6046,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3066 44),(R Z6931 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z819 80),Z4358,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),Z5196,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),Z6254,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3317,Z7330,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7691 u92 92),Z88⟩,⟨(R Z1038 u88 88),Z4652,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1835 44),Z5410,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2768,Z6550,Z2768,Z2768⟩⟩,⟨⟨Z314,Z3879,(R Z7841 u64 64),Z314⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4794 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2152 44),(R Z5758 u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,(R Z6763 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z545 76),Z4146,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1418,(R (R Z4873 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6092,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7033 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z907,Z4402,Z907,Z907⟩,⟨(R u29 Z1569 29),Z5228,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6352,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R Z7490 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z7725 u92 92),(R u65 Z128 65)⟩,⟨Z1091,Z4700,Z1091,Z1091⟩,⟨Z1945,(R Z5467 u100 100),Z1945,Z1945⟩,⟨(R Z2813 u39 39),(R Z6584 u99 99),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3991 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R (R Z4813 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u44 Z2197 44),Z5958,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3006,Z6816,Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4216 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z4902 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z7166 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z945,Z4463,Z945,Z945⟩,⟨(R u80 Z1648 80),(R Z5274 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2553 113),Z6394,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z7523,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38917 ok38917)
