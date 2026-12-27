import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s9885 : Store4 := (node (node (node (node (node (lf 1106053) (lf 6778560549) (lf 139646433460248) (lf 1106053)) (node (lf 114358941237388) (lf 17114775790) (lf 9371954905720602493000) (lf 114358941237388)) (node (lf 1387137825643986964) (lf 3506557) (lf 114362497499206) (lf 1387137825643986964)) (node (lf 1098999269653364932) (lf 900799095143579664) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 4630814725) (lf 197919140266056) (lf 123151745122332) (lf 4630814725)) (node (lf 14429642899) (lf 3162407) (lf 135249057988616) (lf 14429642899)) (node (lf 7822338331541218279556) (lf 13086457880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810635) (lf 117653515763736) (lf 1810635) (lf 1810635))) (node (node (lf 11208417415) (lf 17114718383) (lf 109959484866588) (lf 11208417415)) (node (lf 319523) (lf 3506491) (lf 8707745985290935238668) (lf 319523)) (node (lf 57729259970569) (lf 109964250021960) (lf 57729259970569) (lf 57729259970569)) (node (lf 123160135106764) (lf 109955994976280) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 918813498284261508) (lf 17114783975) (lf 123159664394326) (lf 918813498284261508)) (node (lf 1433647) (lf 3375457) (lf 10066722838) (lf 1433647)) (node (lf 5436448785) (lf 918813493921284112) (lf 5436448785) (lf 5436448785)) (node (lf 15101313244) (lf 109955995058200) (lf 15101313244) (lf 15101313244)))) (node (node (node (lf 1597573) (lf 7047274567) (lf 13422362652) (lf 1597573)) (node (lf 14161207443) (lf 70927023841377) (lf 76974940848136) (lf 14161207443)) (node (lf 11585104751532353863706) (lf 3408255) (lf 13288603718) (lf 11585104751532353863706)) (node (lf 1098999269653250196) (lf 900799098633388048) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 13221568645) (lf 1908937) (lf 918829986595848220) (lf 13221568645)) (node (lf 237595) (lf 3522863) (lf 8707502790911056789516) (lf 237595)) (node (lf 127008023060679) (lf 109964249595932) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510321741) (lf 11677319192) (lf 6510321741) (lf 6510321741))) (node (node (lf 79174032212100) (lf 15906709713) (lf 963886874261880860) (lf 79174032212100)) (node (lf 11074289796) (lf 3457357) (lf 127552744914956) (lf 11074289796)) (node (lf 1044949476249731208) (lf 79166716444688) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 778327) (lf 8321859608) (lf 778327) (lf 778327))) (node (node (lf 1171471) (lf 2023657) (lf 1008916274136809516) (lf 1171471)) (node (lf 61026184060943) (lf 3211625) (lf 107763280150566) (lf 61026184060943)) (node (lf 15101206733) (lf 1143993478645252112) (lf 15101206733) (lf 15101206733)) (node (lf 843877) (lf 1008916274136809496) (lf 843877) (lf 843877)))) (node (node (node (lf 1597575) (lf 15638257863) (lf 15033171996) (lf 1597575)) (node (lf 46732801187861) (lf 3547567) (lf 1062924286098276360) (lf 46732801187861)) (node (lf 1614019) (lf 3539327) (lf 1614019) (lf 1614019)) (node (lf 12618104422856248672278) (lf 8265105194513416765456) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 4765048839) (lf 68726792233005) (lf 1144009971319816220) (lf 4765048839)) (node (lf 1818774) (lf 3522869) (lf 8707601870102859120652) (lf 1818774)) (node (lf 1035945575395639430) (lf 14228414548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369941) (lf 13690830872) (lf 8389369941) (lf 8389369941))) (node (node (lf 109960827576452) (lf 15839592656) (lf 1144031961552699420) (lf 109960827576452)) (node (lf 126455045701766) (lf 3440975) (lf 107761669537806) (lf 126455045701766)) (node (lf 100344237589254090412032012) (lf 918813493921251344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114603743) (lf 954858784151683096) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745239183) (lf 70926889558125) (lf 1144024264971190324) (lf 11745239183)) (node (lf 15973343398) (lf 3449251) (lf 15570108464) (lf 15973343398)) (node (lf 123709085524113) (lf 116557896908816) (lf 123709085524113) (lf 123709085524113)) (node (lf 1925351) (lf 963882476215304216) (lf 1925351) (lf 1925351)))) (node (node (node (lf 1597587) (lf 16577781959) (lf 3490021404) (lf 1597587)) (node (lf 116558232961156) (lf 3522845) (lf 127552476479496) (lf 116558232961156)) (node (lf 46734412161093) (lf 900827137522073616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007699) (lf 95660598853656) (lf 1007699) (lf 1007699))) (node (node (lf 13355786375) (lf 1957999) (lf 109955995058204) (lf 13355786375)) (node (lf 6509797401) (lf 3359035) (lf 9395634188) (lf 6509797401)) (node (lf 40136939708425) (lf 1597564) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389369885) (lf 1015832) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217707533) (lf 134706416615636) (lf 15033172020) (lf 42334217707533)) (node (lf 26941055082509) (lf 3359063) (lf 114359142055956) (lf 26941055082509)) (node (lf 12322848423588385046542) (lf 1143993478645219344) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2089183) (lf 112155286732824) (lf 2089183) (lf 2089183))) (node (node (lf 3288473613) (lf 70927023792239) (lf 9371900862525073948744) (lf 3288473613)) (node (lf 167129056133164) (lf 3391869) (lf 127556503011396) (lf 167129056133164)) (node (lf 14430150867) (lf 963849490866208784) (lf 14430150867) (lf 14430150867)) (node (lf 7315726437) (lf 116556554731544) (lf 7315726437) (lf 7315726437))))) (node (node (node (node (lf 1138821) (lf 15638241477) (lf 360476) (lf 1138821)) (node (lf 114358941237384) (lf 17114775774) (lf 1144024264971616328) (lf 114358941237384)) (node (lf 1387172460461703188) (lf 3539325) (lf 127556637229126) (lf 1387172460461703188)) (node (lf 990909030104334484) (lf 7527172381168909221904) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 9463472261) (lf 197919140249672) (lf 139646432804892) (lf 9463472261)) (node (lf 14429642887) (lf 3457325) (lf 9127854088) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 1335320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827019) (lf 8321728536) (lf 1827019) (lf 1827019))) (node (node (lf 13355901063) (lf 1144045712696983726) (lf 963882476215304220) (lf 13355901063)) (node (lf 1351843) (lf 3522875) (lf 8781532961585907662860) (lf 1351843)) (node (lf 114912455598217) (lf 1008923977362178134) (lf 114912455598217) (lf 114912455598217)) (node (lf 6510338135) (lf 112155286667288) (lf 6510338135) (lf 6510338135))) (node (node (lf 112159850864778) (lf 17114783959) (lf 15033401440) (lf 112159850864778)) (node (lf 34637904994343) (lf 3490145) (lf 107763145932836) (lf 34637904994343)) (node (lf 6510223433) (lf 954842291477118992) (lf 6510223433) (lf 6510223433)) (node (lf 123709958095056) (lf 112155286749208) (lf 123709958095056) (lf 123709958095056)))) (node (node (node (lf 1138823) (lf 7047274535) (lf 13690830876) (lf 1138823)) (node (lf 29139004497941) (lf 3449251) (lf 8707493781512778776584) (lf 29139004497941)) (node (lf 4228309039) (lf 3441023) (lf 13959692368) (lf 4228309039)) (node (lf 1761367) (lf 9371846788543219826704) (lf 1761367) (lf 1761367))) (node (node (lf 13221666949) (lf 16040960235) (lf 954858784151683100) (lf 13221666949)) (node (lf 1946329101) (lf 3178801) (lf 666609713886167052) (lf 1946329101)) (node (lf 1035945575462789314) (lf 1335348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389402717) (lf 426008) (lf 8389402717) (lf 8389402717))) (node (node (lf 900799099506311300) (lf 15973843176) (lf 1144030862041055260) (lf 900799099506311300)) (node (lf 125355399856260) (lf 3490125) (lf 129751768203276) (lf 125355399856260)) (node (lf 630859) (lf 9663873040) (lf 630859) (lf 630859)) (node (lf 8523604055) (lf 139646432804888) (lf 8523604055) (lf 8523604055))) (node (node (lf 3154255887) (lf 2007273) (lf 1144024264971190316) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 3228009) (lf 108862791794726) (lf 91277957943850287122169870)) (node (lf 123709085556881) (lf 9664036880) (lf 123709085556881) (lf 123709085556881)) (node (lf 1892581) (lf 109959484866584) (lf 1892581) (lf 1892581)))) (node (node (node (lf 1204363) (lf 15638257831) (lf 1015836) (lf 1204363)) (node (lf 10000416900) (lf 3375389) (lf 107761266884616) (lf 10000416900)) (node (lf 1630403) (lf 107212047581200) (lf 1630403) (lf 1630403)) (node (lf 135804116066455) (lf 963849493416689680) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9597689991) (lf 15906726093) (lf 112155286732828) (lf 9597689991)) (node (lf 1818766) (lf 3359031) (lf 91268860657676) (lf 1818766)) (node (lf 1646665) (lf 15033720928) (lf 1646665) (lf 1646665)) (node (lf 6241820701) (lf 14227767320) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 2007157) (lf 139646433460252) (lf 13624270987)) (node (lf 1035923583015338118) (lf 3457359) (lf 9932505108) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 954842291477086224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1843423) (lf 95665833492504) (lf 1843423) (lf 1843423))) (node (node (lf 783705509597364358) (lf 14020102025499227619420) (lf 1008916274136809526) (lf 783705509597364358)) (node (lf 15973343374) (lf 3187075) (lf 1048624) (lf 15973343374)) (node (lf 14027399313) (lf 123154966773776) (lf 14027399313) (lf 14027399313)) (node (lf 1892547) (lf 112158508154904) (lf 1892547) (lf 1892547)))) (node (node (node (lf 7158066364012550996100) (lf 16577781927) (lf 109955994976284) (lf 7158066364012550996100)) (node (lf 14228299908) (lf 3178789) (lf 129751499767816) (lf 14228299908)) (node (lf 117111747322053) (lf 918841536031588368) (lf 117111747322053) (lf 117111747322053)) (node (lf 104576584825608356753915930) (lf 109955994845208) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10134610055) (lf 8523735087) (lf 112155286749212) (lf 10134610055)) (node (lf 6509797393) (lf 3391803) (lf 1062926485121531916) (lf 6509797393)) (node (lf 44535120453641) (lf 17047249022) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305045) (lf 17046683672) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 2023543) (lf 15033172022) (lf 42334217805837)) (node (lf 59926672416805) (lf 3424599) (lf 9002947938064399990804) (lf 59926672416805)) (node (lf 12322920488879407054862) (lf 9663905808) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1843297) (lf 117653515960344) (lf 1843297) (lf 1843297))) (node (node (lf 3288473609) (lf 115457138711704186634616894) (lf 8265105225299742343240) (lf 3288473609)) (node (lf 167129056133136) (lf 3416479) (lf 129755526299716) (lf 167129056133136)) (node (lf 12544308438262509879316) (lf 900799095143563280) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7047258181) (lf 1144030862041055256) (lf 7047258181) (lf 7047258181))))) (node (node (node (node (lf 1204357) (lf 15906676933) (lf 426012) (lf 1204357)) (node (lf 114358941221000) (lf 17114710238) (lf 76974404886540) (lf 114358941221000)) (node (lf 11437512784544503578646) (lf 3359103) (lf 129755660517446) (lf 11437512784544503578646)) (node (lf 1098999269653364884) (lf 7822320286348798918672) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 10000343173) (lf 1908967) (lf 95661135872028) (lf 10000343173)) (node (lf 117657878806662) (lf 3506477) (lf 6051171644292049518604) (lf 117657878806662)) (node (lf 8412670170696942895236) (lf 109964249595928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1728715) (lf 139646432673816) (lf 1728715) (lf 1728715))) (node (node (lf 13356032135) (lf 16040960209) (lf 112158508154908) (lf 13356032135)) (node (lf 1368227) (lf 3547567) (lf 108861046964236) (lf 1368227)) (node (lf 1044949476249747652) (lf 123158389555296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 794719) (lf 116553870049304) (lf 794719) (lf 794719))) (node (node (lf 112159649513604) (lf 16577896681) (lf 139653010145376) (lf 112159649513604)) (node (lf 26941189316623) (lf 3514795) (lf 108862657576996) (lf 26941189316623)) (node (lf 5436416017) (lf 963849490866077712) (lf 5436416017) (lf 5436416017)) (node (lf 15101313232) (lf 8321941528) (lf 15101313232) (lf 15101313232)))) (node (node (node (lf 1204359) (lf 7449927719) (lf 14227767324) (lf 1204359)) (node (lf 46731190542357) (lf 3482023) (lf 81372987424776) (lf 46731190542357)) (node (lf 8523341879) (lf 3473791) (lf 8523341879) (lf 8523341879)) (node (lf 12618104422856248672326) (lf 7896125277042280857616) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 2617319431) (lf 16040943819) (lf 963865983540641820) (lf 2617319431)) (node (lf 10478164980977407000588) (lf 3244337) (lf 8781316788803793485836) (lf 10478164980977407000588)) (node (lf 963880284776317062) (lf 13423108168) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6510321693) (lf 442392) (lf 6510321693) (lf 6510321693))) (node (node (lf 109960357789828) (lf 15973843152) (lf 1008923970718318620) (lf 109960357789828)) (node (lf 1368103) (lf 3359055) (lf 9396289548) (lf 1368103)) (node (lf 15772262603) (lf 79167790186512) (lf 15772262603) (lf 15772262603)) (node (lf 1040479) (lf 95661001654296) (lf 1040479) (lf 1040479))) (node (node (lf 9731956875) (lf 1024123) (lf 8265042160611307880494) (lf 9731956875)) (node (lf 131403384938639) (lf 3482023) (lf 13153894448) (lf 131403384938639)) (node (lf 14027432081) (lf 9664102416) (lf 14027432081) (lf 14027432081)) (node (lf 1876163) (lf 1144024264971190296) (lf 1876163) (lf 1876163)))) (node (node (node (lf 1597579) (lf 16040911047) (lf 17046683676) (lf 1597579)) (node (lf 14228299922) (lf 3473693) (lf 108860778528776) (lf 14228299922)) (node (lf 1663171) (lf 107212047613968) (lf 1663171) (lf 1663171)) (node (lf 1108007568553951430) (lf 229400) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 10134560903) (lf 15906676941) (lf 117653515960348) (lf 10134560903)) (node (lf 14899396750) (lf 3408183) (lf 8707610877302113878028) (lf 14899396750)) (node (lf 44535120453701) (lf 15033983072) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389369933) (lf 14362001432) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957921293) (lf 68727329169461) (lf 15033172012) (lf 24740957921293)) (node (lf 3154485291) (lf 3539279) (lf 107762072190996) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 963849490866044944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114587351) (lf 1144009971319816216) (lf 17114587351) (lf 17114587351))) (node (node (lf 3288473615) (lf 14020102025499227553884) (lf 1144037459110920246) (lf 3288473615)) (node (lf 130853629116558) (lf 3219847) (lf 108864805060676) (lf 130853629116558)) (node (lf 15101206673) (lf 9664692240) (lf 15101206673) (lf 15101206673)) (node (lf 1990819) (lf 1144026463994478616) (lf 1990819) (lf 1990819)))) (node (node (node (lf 2483101701) (lf 15503777959) (lf 116553870049308) (lf 2483101701)) (node (lf 1237015) (lf 3195173) (lf 130851011411976) (lf 1237015)) (node (lf 125908377215173) (lf 954870333050617872) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 112155286536216) (lf 1827037) (lf 1827037))) (node (node (lf 11208351879) (lf 17114718443) (lf 8321941532) (lf 11208351879)) (node (lf 6509764625) (lf 3440955) (lf 76974404272140) (lf 6509764625)) (node (lf 57729259986953) (lf 109964249595948) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101305037) (lf 95660598984728) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 69826975031351) (lf 123158724870216) (lf 112709673787531)) (node (lf 11068532859376786292748) (lf 3473751) (lf 127553281785876) (lf 11068532859376786292748)) (node (lf 1712209) (lf 79167790219280) (lf 1712209) (lf 1712209)) (node (lf 8657838161) (lf 8321925144) (lf 8657838161) (lf 8657838161))) (node (node (lf 79724190736521) (lf 115457138711704186097745982) (lf 9371909869724328706120) (lf 79724190736521)) (node (lf 3691421747) (lf 3441021) (lf 130855037943876) (lf 3691421747)) (node (lf 117112149942421) (lf 954842291477315600) (lf 117112149942421) (lf 117112149942421)) (node (lf 7047258149) (lf 1008923970718318616) (lf 7047258149) (lf 7047258149))))) (node (node (node (node (lf 1335429) (lf 16443547845) (lf 442396) (lf 1335429)) (node (lf 10134659219) (lf 140204243271902) (lf 81372451397652) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 3383707) (lf 130855172161606) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 8265042144118633463824) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 11074084997) (lf 15638257865) (lf 900815587817930780) (lf 11074084997)) (node (lf 13745439023113) (lf 3457327) (lf 7305550241306580729868) (lf 13745439023113)) (node (lf 5839069255) (lf 1335324) (lf 5839069255) (lf 5839069255)) (node (lf 122060556353738) (lf 360472) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 40133852274697) (lf 16040927441) (lf 1144026463994478620) (lf 40133852274697)) (node (lf 10773348923200854310916) (lf 3375437) (lf 8707754992490189996044) (lf 10773348923200854310916)) (node (lf 1044945627757707400) (lf 1144037463741677664) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523620447) (lf 117653515894808) (lf 8523620447) (lf 8523620447))) (node (node (lf 112159850864772) (lf 2023669) (lf 918844280247222316) (lf 112159850864772)) (node (lf 61026184060967) (lf 3178857) (lf 11006902308) (lf 61026184060967)) (node (lf 44535388905489) (lf 79173158928400) (lf 44535388905489) (lf 44535388905489)) (node (lf 15101296848) (lf 954873077803057176) (lf 15101296848) (lf 15101296848)))) (node (node (node (lf 1335431) (lf 6912794663) (lf 14362001436) (lf 1335431)) (node (lf 46732801155093) (lf 3514795) (lf 9127198728) (lf 46732801155093)) (node (lf 8523341871) (lf 3506559) (lf 8523341871) (lf 8523341871)) (node (lf 12617996332616565440534) (lf 7896161305839299887120) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 2617368583) (lf 1941613) (lf 95665833492508) (lf 2617368583)) (node (lf 1228942) (lf 3424565) (lf 7305649320498383061004) (lf 1228942)) (node (lf 1035937878814244998) (lf 13423370312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6241820749) (lf 13422362648) (lf 6241820749) (lf 6241820749))) (node (node (lf 109960827576454) (lf 15973810384) (lf 117656066375708) (lf 109960827576454)) (node (lf 10847144907794593103878) (lf 3408207) (lf 8707908114877520871436) (lf 10847144907794593103878)) (node (lf 1053954476615417994) (lf 79168327057424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15101321431) (lf 918829986595848216) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731956871) (lf 1040507) (lf 1008916274136809524) (lf 9731956871)) (node (lf 11745411214) (lf 3252619) (lf 13288128560) (lf 11745411214)) (node (lf 15101206729) (lf 109960827043856) (lf 15101206729) (lf 15101206729)) (node (lf 1876131) (lf 954875276826345496) (lf 1876131) (lf 1876131)))) (node (node (node (lf 1335443) (lf 16040911015) (lf 95660598984732) (lf 1335443)) (node (lf 116558232961156) (lf 3490077) (lf 114358336749576) (lf 116558232961156)) (node (lf 1728707) (lf 10939924496) (lf 1728707) (lf 1728707)) (node (lf 680011) (lf 2953019416) (lf 680011) (lf 680011))) (node (node (lf 11208302727) (lf 130307833233612) (lf 8321925148) (lf 11208302727)) (node (lf 1946361873) (lf 3424567) (lf 747674512547692556) (lf 1946361873)) (node (lf 57729259987013) (lf 1335420) (lf 57729259987013) (lf 57729259987013)) (node (lf 6241755165) (lf 15033171992) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 16443547861) (lf 123156980039726) (lf 42333143965709)) (node (lf 59926672416811) (lf 3539285) (lf 9002893894868871446548) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 79173158895632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1827031) (lf 109955995041816) (lf 1827031) (lf 1827031))) (node (node (lf 1140957193) (lf 14020088513050675347548) (lf 9371864833728054919240) (lf 1140957193)) (node (lf 26941189365777) (lf 3375485) (lf 114362363281476) (lf 26941189365777)) (node (lf 5839167571) (lf 900799095143497744) (lf 5839167571) (lf 5839167571)) (node (lf 8929278100447367282850) (lf 963886874261880856) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 2483200005) (lf 1621353597059760200) (lf 117653515894812) (lf 2483200005)) (node (lf 47832447000599) (lf 3227941) (lf 134149546344456) (lf 47832447000599)) (node (lf 8412670172896167502018) (lf 963877532305375248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810643) (lf 116553869918232) (lf 1810643) (lf 1810643))) (node (node (lf 13355835527) (lf 17114718439) (lf 139646432886812) (lf 13355835527)) (node (lf 303139) (lf 3473723) (lf 107761535320076) (lf 303139)) (node (lf 44535120437257) (lf 918844288233209928) (lf 44535120437257) (lf 44535120437257)) (node (lf 14832804045) (lf 3624239128) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 17114783987) (lf 123158993305676) (lf 112709673787525)) (node (lf 11068532857727317475340) (lf 3539291) (lf 134150351650836) (lf 11068532857727317475340)) (node (lf 6510223437) (lf 79168327090192) (lf 6510223437) (lf 6510223437)) (node (lf 12987084341976450695248) (lf 139646432870424) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 79724123619464) (lf 115457101795695841518534718) (lf 1008916276016054344) (lf 79724123619464)) (node (lf 29140480991253) (lf 3473789) (lf 13154385988) (lf 29140480991253)) (node (lf 121510330671253) (lf 963849490866274320) (lf 121510330671253) (lf 121510330671253)) (node (lf 7315693605) (lf 117656066375704) (lf 7315693605) (lf 7315693605))))))
set_option maxRecDepth 524288 in
private def p9885 : Prog := (q (q (ReplayFast.packedGroup 6 0x9e01b80270095002e0ba816900c612e40ba816900c6091c0b7813d02ea05a4031824702de00bc2628215052e04ac0058001029e13240a081cf097e0484091817d040e084a017c2bb02ea05a40318247048a05bc03d837707060adc26784c7096a055c01784a8857705d40b4806302de011415d84c4855f0ddc1c18231055d0aee0b4817500c612e40b7816902ea091c031813d899201ec09e836e856f08c41c442af8712110405b83ea8163074c05842ad8a12128c09c84fe8553049c24a42a383760602146c13909c509c624d84a304e2127a109c1bb0a1903ce07e80f2807b00f4109427d821e09f2043c10d056d00ee01d808684bb124c12e849884ff02e418a425784ae13e409c850284bb04dc24a4257827a050427a405f817a02ec1ca401b80be006a119c1eb0465029e270848f014e134a0a4c00b0291033e11880ce841f03f400941918006064207bc1b30551027e11d809e81d7023c107407381aa03dc075401381aa0aea006c013001a01ca077c10b057d027e08680ef04ba027c15642238306061412b8122839b09540d8808f058903be0e580ee81e7027c07940d7857a035c1464109855e0422079c10d04ba0ab412040c18052030206fc2a301bd03be12e827e808303cc02080ee81e703cc11180ee832f06fc17a4191800201ca075c10f00d608ec0e68161029603aa0adc1c905620b640ad8197032102d6085810f08e9028e0eb80a301690bb6058803b01650b6e0118048818b0764062420180ce08f4100427d839a09f20c7c14b024e063a164c033009505960b2812702b10a9617d8211036b06d411882da818b031401e8220811302c404480a481bb03dc06a81b50462016406e82a505920a32172c0f101e600f40684263816202cc01d807282ff07640d780b10166098c01d817e8293004c0524039829200e40a242db80b20a360b082ec81bb08c402c80dc84f7057c14641e5839a0792120c10d048109860d882e484bf074c0f04241839609ea11bc24100cd06be0ec82828337052c0d7819a844f098412f420183b2019c141823f04bd063e0e48177044e063a010c021040202fa046c237069e02341af42378122023c1a4419584c6065211ac0d9080500ae01582ee846707c411b421384260b6a0fbc233046a07da16ec0a10146006a146c1a905d9079606a806b03c9089e0ac828d05b9079607b810f04760792094c22702520512107c17702f5033e0da820f019d0b4e13181d50505026e0d482d3013509de120828481d703ac13b815a86070ad412a82990606033a07fc0ff01590bf60dd82b8819f08c40da80ce85f706d404d42f184aa0b12176c14b02a50b2e18782cb02be077a172c25504e50b16162827285c70a6416b42df82ea067216ac14b02b50b4e18082cb03bd0ade137825d01fa0ada143c1cd02960a1a13ec23b04f90b1617e8102850f09f4143815a856f0adc13f427b84ba09ea15fc0fd03110ae60e781e0856b06bc02d82a9812202b2153c1bb03c1085e10b80ac819b0334078427785520b5210bc2bd052908461648300841f0bfc15e8152841b02ac26a40ed807a03b20d1c1d70161068607582a7057d055e01f829681cb075c05940c7841a068a021c043042100be01780e50416031a0a1c0290286012a0aac2b5020903060aa81a102ad00c610780310a22143c06040ed81da085c16d4087810e0ae2111c21701a108860ec80b28407080c09141e9844607a411040d383b202d2062c0c501a5026e136809a819f09b413b40ad815202b2060c0c1019d09fe137827e84f709bc13d427384da09ca13ac26d04e909f6137827c85330b1414c42cb85ca0b8a164c2e505950af617682c8855f0bc415742bb85f60aea159c3070565066e16f819a82130af408442bf857e042215dc2bb021104be089812e829f045428c40cb822a053a061c0c30195048608881208193030c06441238222048a08fc111023d0b060208310857301b400d403980720b32150c039052f085418641a5852e042417282c082ff0294009807282fb05fc0be41a381820b4a063c0c1018d062618382b90211061e0c3819f03110496088812481f706940d18194818f033c07d80c70541143e070807284bf097c0fb431184260342185c1d901610b4e07380ce808b011416942f38506090a095c113025504be01f812e85df021c04942c382de0672151c2ff05da0a8a0bec17d034d079e0e980b283cb03ac137850e811302240d3419d83ce06740f242b78622042416282c2855b041418582f1056d0aae17782ac818f0bcc15540bf817e031a033c1d90509018e031800300cd146e12f8282813708c413a409583a20a12028c095000a026a027c0510002013a28cc22d029d04c6021813083270c1417041318226064c10c813081a3031406842f582f2069a14ec2f505390846108830c825b044c096430d822604ba10ec215043a03c2169c1130a310a1e18682d284370ac417b40d381a6085c10d82868a33087409742db818a034a166c11302610ac618382cc85230a4415842d9860e0b62146c28d05a50a2e14582da8a2f0adc17882d085fb0abc17882fc8a2b0c1417b4089811202c2289c115022e069a14dc29b0a230bcc15042a985220aa2287c50f04f90c36176830c8a1f0c34153c2ed054d14360bc818485f30bec17c4305860e0c12147c28f052d) (q (ReplayFast.packedGroup 6 0xc61448444802b005404d802d035e00fc033823d03b2076c110830b00a60004018808904ce070402e8187023a081405c84030826103c2048231024e141200ac015005a02e405e810300821054144844f086e10f421780fd013d02ee12a80ea813708dc0bf4015806e00540e1830b013a088403481d90352057c0ef82e10506019c12d823902b50206110806d0616000403280c909e6133411a84e6806f00b405c840e802b00dc05c80bd06ba00541b34037817200b401b804180e2010403a4037835200dc0e180f90596090413e8424806f10b4068844f006e107a016c09b005a002c05d402d81d200b404082d3022103a6016808105a6036e05c80bd020502060168081021e042417d82ff057a08c4152827b00b60d22040c02d017a02e41ad402d83ae00b404d40238102020c011806481370b4c04d40d38462036a04dc09b01d2034c1e780b9085103a604d83f50172111a05dc0e906a202ec1ce40e9817202f41b040d38136034c1ce809b01a60fcc144827d06120f8c05483d901da0f0a069c0b90816026e069809b07a603a41cc81010779026e05c8431085e071c144815f0136105a08ac05f0695044608482890221040e1b4828906cd034e072806901a6039c08140d38172034c089c4150512104a069c0d301f104461d280bb06b1043e1a680bb072d04261d180bb06ad040e06983cb08020e94080c2fb0462016c06d40f988a6005421140ed821e09bc10740e182be03b2019c1f101c1006e019801a802f02a407e80168023004413e40ed838a0b52012c029004a060a05fc24f017e090a074c3d505120f4a073c3bb05120ee2065c0fd0116040a046c08d06c60d4c045837c80a708b402980ca81a7043c06940e180ba08fc14040c7819e0ffc06380b7089d034613e8450819f034400280cf01a20fc41d083db03a60a9c1e3830307ed033e06380b701a200140638443029605840e9841f00b2033c21a8255054e1122068c0d1089a0ff405b80c681a3031c06880bb0741034605e80c787260d941bf837901a2074c153838f0606031a06dc21104f5034e11d815f050d03461c8836501720d5201dc03b04a1031e002838c807f086401f40c3840e047a01fc2cd026200fc069407d81fa0bc200dc07d05b5001e003801a8013001c004405d800e0172025c007009500ee003803a8063001c0184077829601da024c1d30092098a05fc24f04560942052c1b3012205ea002c1690339000600280010149025e20a846501720eea044c2ed0111021e0e5808680ef07240b2404983a209da010c0fd0399005e0d282b4800f001c199832301720c9a007c16d0109001e0f78007002e07d404c8259012e003c161812506460124010832a809302641984021811e0124196848d008e04fc18b833702ea0082024c4d704aa0cda007c007001e013403b80488133074c153407782e2067203ac071015d00ae0c2802b030101ae01f812c80c306f40b581e280130024100405d8012089a025c00905b900ee00481f68063002401d4027804e0bda00dc00900ba006a013c30504f9002e0eb802c8013002c0048335004e00c201ec28905f500de28a82fa80630c4c05d8320805b01c40594027817a09fa00fc0710441002e005801f065d008612a84da803b09a412840198212040200ac1c502be026a008c19303bd002600482290031002612f800b037a0cfc1a080190022002400a82df063201840ce824900960074118833c803b007403b807b097500762488079091500660ce8113002200240888019028e05c40244019801605d418c800b064a02dc194400b8012004400581330099002e0898111007a006412b82470492009c0168031003a002c09c84fb09fa07fc06d8021017e03e414f400b83e60044068800a805b07b400480c28017044c08884f509d61414283802d01b6002c06340318032044c088828d09c9009e00c81130222009c27640198032044c0358037068e00c41548342806f0064035834502260444156803d006e09241238271093a099413c84a080d70ce4035811302220ab4144833a80d700f401b8249048e09c41328280806f044c088825c8063075401b4019807a01ac0ba81130222006427a825702d213bc03d831b02320c7413580308033044400c8009002a04e403a81bb037a05d403084bf00ee0c5404c820c80eb045408b81d3034d01ae08984950222124c01e807500d6002400a8169091e01e4030848880eb05d401e406b80d6049c18f406b85fa073c18e8513023206f418d403d8226044401e8493092a04d424b403d8226044401e813b027e13d201ec113022213dc09c8500803f044c0888173003d00de0898117032900c60888117054500be14c819a804f04e4277402181c203a407384d1007a13a200fc2290289002e14d80208007091c001817502d2018c2644003801605d40b48063091205d40b48063048a05bc150801f03ce00cc0a18027005e12d426081fb000500be0fc8063004e12cc001c0630416087c17384c5006600c400182c8804f00cc017401f82de0a840ba816900c612e412280ed004e00dc035801f094a12c403a82ae803f0824031815d03fa087c174829d003e036c265401f88ce106c05f8021029606dc00f821702a101ae01384c7094e12bc06d81e906ee0bac03580f9855603e201bc037005f131409b8143097d) (ReplayFast.packedGroup 6 0x1e42444021802a022c01a401f80b608c40a9401d805204840dd8222800b0504002401b8272001200bc137000900460238004801308740278045025e028a002c03b002200240118005081200dc05b8021003a005c01c80a9005e010400d4009800a102401b80b70042007400b802504da02a40d7801f0616096c01d80090035001616f8005013200440638409016e0e141c4837b04aa025416b8291019600ea008c4090022026415c819d037a05d400180b707060e141c4837b06060dda002c0050005008e01181d307da11f41538409090611e423880b7012a0e2c16b8061053211dc15a846a807700ec16f8381087202dc1f0404f843a0c32026c2a700a1012e00a80b70069012605b802d05be0daa015c02b03a610641cb819d03c20b7c0b781bb06ba106c20e8051008e023c01fc04f09190006000803e80070004001403d800202d201dc00108e500e6000847a806f00041f4403580020eda019c00108c100c60008456805b000422a402b80021082013c00108bd0096000847e80470004240402180020e1a00ec00108dd006e000846c802f0004234401580021042009c00108b10046000845c801f0004231400b80020dca004c09d00a9001e22d8001802a010400780b90752002400a800102da01bc00780b90022004c00581ad076a03940d1806d0142012c0038085003a006a009c00f0172004c1dd4015801e02e408a400b801e02e400480150022005c00583fe802f003c00480b90152004c035840107a600b41e4401581720422007c413002a010400740158066017c1a4400f80d600d40158009001e008c2038021002e002401080230356005400ec22f004d0056009803102da093400e840f03ae0054206400f806a004c01580310012008c22881d701ca068c21f82ed00da02840258021000e112c0df8179004a003a01ac02b006702f41ad402b8356004c0048399074a01ac019800100220e8413e81a306120be41308273073e094c0df802a80670e641a48013074a00240f2810e802f10b400b842a805b09f418480ed07c9005e004800102da004c00b842702c6142a011c0090021005e08d8229025202fa00ac197029a03ec10a82f28027002400b809a8013004c073800901b5004e04d80098012008c05c80e6801301cc00a82d3076a077401180b901ce00cc035800902da00cc05c806b001205cc05483af076208dc03581c307520e9c1d680fd021607640d780b30296049c12d80690025002605c802d031600d40048229023a00e201ac18b025601641d7402d80a2136404883b28047044c03980150729004e0ac82cf05a2004c1458199031900460358011002f01cc0004011802202e40ed840701e6025a008c06b000205b400881d9007606ba008c04107760ea41d383ad01020e52000c00100d6005c01e8010800300b403a80710002052402b8023006a05cc0264017805a00dc110830b00ce06bc0628049000201a4036809d0472096c032807d00fe09b400b83c3073a0f8c0548054802f01dc054801701aa016c02984b701c612f200bc3bf01c203f4085801680ef01dc1cb407f87920f941d180a90112015203ec037079e0f4c1de807781c2086c17d406f80de02bc01a8082807b01ac01b80a5015601f405480bb006e057c1e1802f07c5004601b83bb005a00dc00883a1078e0ffc01e8076802300dc0358011079e0f0c1ce80d5015208ec04383e2802300dc06081c500fe0042060c39907a60ef401ec05b007902ee0af80768157057c1e740a582be0e7203bc02d00ed02560d880ba80ff005403f403383d600ca02cc16300b1022624380ab09090206054802e807b034c01e407f835a06a41ce407d82be0fd200dc01b018101de01b83f080e707640d7816d00770a1411f851b04d200ea035c40501720eaa02ec19105910166093850080af020c03f816d00c9014e0dc826d00b6014c17d82f70602062414780fe80ab03f4085801302a9006607e810b0031014e118805b01be0bea024c00105dd00be06a802e807f116407e845a805705e4015402f8476021a00bc5170209000e1db805d005e02c404e82fd00c6005c1a8839d07c60f0c1f7805500ee0fd408683f3033a0f640288003012203f407b807d095a0a4c13c823b05660f3c0668106802f018c01782fd03ce00fc029801700920b0c0ce800300b201ac01f80630322015c090807307a20ef418183cc80e701cc11d83c50232130a024c04906a5005e137803f07460d5c1f283c907f206dc086805107ba024407b80170956035c14a4053807e01dc17e805280ef0254001819c805f0264017835107e20fbc0bb839d07860fcc02a83d904aa03dc17180a4805f00bc06781e700d202041a983c5036a0b1c15882c300ee01aa040c0b1013a079c0348049058601ac0b3818e80930d241a68303069d00be024826f018e072c0174049880201240a480b080fb02440d8807c80d70f041f5839b07ce0c0c1eb402f87fe0f241d183f9005e0f7202ec2df076d01661728233044a092a013c02704e900be05482b502ee00ba02bc39707320d2406e83a280a70f2c20083df074a0c0c1fd4045825601ac10a804501e900fe01f805900ae0e5a01fc34900b60d3200ac0150172102a01bc037013600c201bc031005a02e40404031802a00dc05c8031088d00de01b80150172111c21d80f30865))) (q (q (ReplayFast.packedGroup 3 0x104018803d004e0394034800f002a06e4054826d000e004c000802d012e008406a823b01de068400c829301b202b2013c02b004e096c0d78035000e0004019809f012d00ae025803b0015009e013804b001600540548041013a0c2c0038031002600cc016802f012d009e00a80a90096002c007826d0082001c018801300aa00b200fc01f02ea001a00fc045005600e40ba816d02ba00540858027029606e405480d504da007c1638001031101160ba803b808200c2015c16d00060124015403982ea003a00dc4ef091e006c276401789e213b400b84ee806f05cc0b7804b001500a626484bf002e1312012c07b0047) (ReplayFast.packedGroup 2 0x6a000c00f003e008401b80630026001c0cf802b00020094247400180ba0004004801700f200a200ec37106ea09541b6401b8036010c0534001803a0002015c04d0001009e05880008043079c0004019854e000200ac1bb0001004e0e98000801f05a4000400b833a0002003c1e10003009c169804b0016)) (q (ReplayFast.packedGroup 1 0x1352003c01d09bd000601b801f0002004c00380150056023401f4001801e007c0318021004e000c01b8001048e0b04078805d001a064404982030046) (ReplayFast.packedGroup 0 0x2c0098037001e000c0008011003e0064015808d000e09ac06184dd000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9885 : (runProg 5 (evenMask 217) (s9885,get4 s9885 0) p9885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h44 h79 h80 h88 h96 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u120 (R u96 Z3308 96) 120) 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u86 := (R u96 (R u94 (R u93 Z1528 93) 94) 96)
  have u78 := (R u96 (R u94 (R u93 Z1529 93) 94) 96)
  have u126 := (R u96 (R u94 (R u93 Z1530 93) 94) 96)
  have good : Claims4 f s9885 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2532 49),(R (R Z5056 u76 76) u126 126),(R u65 Z19 65)⟩,⟨(R (R Z403 u80 80) u88 88),(R (R (R Z3259 u95 95) u125 125) u128 128),Z5782,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1328 u28 28) u30 30),Z3878,(R (R Z7769 u44 44) u108 108),(R (R Z1328 u28 28) u30 30)⟩,⟨(R Z2183 u108 108),(R Z4839 u91 91),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z5097 u78 78) u86 86),(R u1 Z45 1)⟩,⟨(R u79 Z551 79),Z3498,(R (R Z6867 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1760,(R (R Z4052 u76 76) u78 78),Z1760,Z1760⟩,⟨(R u109 Z2315 109),(R (R Z4915 u76 76) u78 78),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z2822 120),(R (R Z5155 u78 78) u126 126),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3595,Z6996,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R Z4584 u126 126),Z1834,Z1834⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z4956 u76 76) u86 86),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(R u124 Z3030 124),(R (R Z5403 u20 20) u84 84),(R Z295 u78 78)⟩,⟨Z1148,Z3758,(R (R (R Z7336 u44 44) u88 88) u108 108),Z1148⟩,⟨(R u39 Z2034 39),(R Z4759 u78 78),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z4992 u76 76) u91 91),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u49 Z2578 49),(R (R (R Z5078 u20 20) u78 78) u84 84),(R u65 Z23 65)⟩,⟨(R u65 Z447 65),Z3267,(R (R Z6724 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z3882,(R (R (R Z7781 u44 44) u108 108) u128 128),(R (R u29 Z1483 29) u30 30)⟩,⟨(R Z2188 u108 108),(R Z4866 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨(R u65 Z65 65),(R u124 (R u120 Z2671 120) 124),(R Z5106 u78 78),(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3543,Z6896,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1799,(R Z4152 u78 78),Z1799,Z1799⟩,⟨(R u45 Z2331 45),(R (R (R Z4938 u20 20) u76 76) u84 84),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u120 Z2878 120),(R Z5172 u78 78),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),Z3675,(R (R Z7016 u44 44) u108 108),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨(R Z1870 u108 108),(R (R Z4733 u76 76) u78 78),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z4964 u76 76) u86 86) u126 126),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z300,(R u124 (R u92 Z3087 92) 124),(R Z5468 u86 86),Z300⟩,⟨Z1158,Z3794,(R (R Z7590 u44 44) u108 108),Z1158⟩,⟨(R u120 Z2070 120),(R Z4767 u78 78),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2490 49),(R Z5016 u76 76),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u113 Z2604 113),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u65 Z27 65)⟩,⟨Z478,Z3339,(R Z6824 u88 88),Z478⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3886,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2212 u44 44),Z4889,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u1 Z104 1),Z2754,(R Z5114 u78 78),(R u1 Z104 1)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z3570,Z6954,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R Z1817 u103 103),(R (R Z4286 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2335 45),(R (R (R Z4943 u20 20) u76 76) u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z5182 u78 78),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z986 u84 84) u91 91),Z3683,(R (R Z7130 u44 44) u108 108),(R (R Z986 u84 84) u91 91)⟩,⟨Z1946,(R Z4742 u76 76),Z1946,Z1946⟩,⟨(R u109 Z2411 109),(R Z4972 u76 76),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u79 Z334 79),Z3169,(R Z5616 u90 90),(R u79 Z334 79)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z3861,(R (R (R Z7667 u44 44) u88 88) u108 108),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨Z2074,(R (R Z4792 u20 20) u84 84),Z2074,Z2074⟩,⟨(R u113 Z2511 113),(R Z5023 u76 76),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2615 113),(R (R (R Z5089 u78 78) u86 86) u90 90),(R u65 Z32 65)⟩,⟨(R (R Z510 u78 78) u90 90),Z3458,(R (R Z6863 u44 44) u108 108),(R (R Z510 u78 78) u90 90)⟩,⟨Z1723,Z4012,Z1723,Z1723⟩,⟨(R u45 Z2307 45),(R (R Z4907 u76 76) u78 78),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z118 65),Z2787,(R (R Z5128 u78 78) u91 91),(R u65 Z118 65)⟩,⟨(R u16 Z790 16),Z3589,(R (R (R Z6975 u44 44) u88 88) u108 108),(R u16 Z790 16)⟩,⟨Z1822,(R (R (R Z4308 u20 20) u84 84) u126 126),Z1822,Z1822⟩,⟨(R u45 Z2339 45),(R (R (R (R Z4950 u20 20) u76 76) u84 84) u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z263,(R (R Z2997 u90 90) u126 126),(R (R (R Z5347 u20 20) u84 84) u90 90),Z263⟩,⟨Z1107,Z3716,(R (R Z7265 u44 44) u108 108),Z1107⟩,⟨(R u39 Z1999 39),(R Z4750 u76 76),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z4982 u76 76) u90 90),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3216,Z5773,(R u16 Z367 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z3874,(R (R Z7748 u44 44) u108 108),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨(R u109 Z2110 109),(R Z4807 u86 86),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2523 49),(R (R Z5040 u76 76) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2551 113),(R (R (R (R Z5073 u20 20) u78 78) u84 84) u86 86),(R u65 Z20 65)⟩,⟨(R (R Z404 u80 80) u88 88),(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z5788 u126 126),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1330 u28 28) u30 30),Z3879,(R (R Z7776 u44 44) u108 108),(R (R Z1330 u28 28) u30 30)⟩,⟨(R Z2184 u108 108),Z4859,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z5101 u78 78) u86 86),(R u65 Z62 65)⟩,⟨(R u79 Z556 79),Z3531,(R (R (R Z6868 u44 44) u108 108) u128 128),(R u79 Z556 79)⟩,⟨Z1761,(R (R (R Z4058 u20 20) u76 76) u84 84),Z1761,Z1761⟩,⟨(R u109 Z2319 109),(R (R (R Z4919 u76 76) u78 78) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2839 u103 103),(R Z5159 u78 78),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3596,Z6997,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1857,Z4676,Z1857,Z1857⟩,⟨(R u45 Z2383 45),(R (R Z4957 u76 76) u86 86),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R u124 Z3031 124),(R (R (R Z5410 u20 20) u84 84) u126 126),(R (R Z297 u78 78) u86 86)⟩,⟨Z1153,Z3762,(R (R Z7524 u44 44) u108 108),Z1153⟩,⟨(R u39 Z2035 39),(R Z4761 u78 78),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z4993 u76 76) u91 91),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u49 Z2579 49),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u65 Z24 65)⟩,⟨Z471,Z3333,Z6726,Z471⟩,⟨(R u29 Z1564 29),Z3883,(R (R (R Z7802 u44 44) u108 108) u128 128),(R u29 Z1564 29)⟩,⟨Z2189,Z4867,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z70 65),(R u113 Z2708 113),(R Z5108 u78 78),(R u65 Z70 65)⟩,⟨(R u16 Z682 16),Z3545,(R Z6905 u88 88),(R u16 Z682 16)⟩,⟨(R Z1812 u103 103),(R (R (R Z4262 u20 20) u84 84) u90 90),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z4939 u20 20) u76 76) u84 84) u90 90),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z190 u84 84),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z5177 u78 78),(R Z190 u84 84)⟩,⟨(R (R Z933 u84 84) u90 90),Z3677,(R (R Z7017 u44 44) u108 108),(R (R Z933 u84 84) u90 90)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z4735 u20 20) u76 76) u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u45 Z2394 45),(R (R Z4965 u76 76) u86 86),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u39 Z310 39),(R u124 (R u92 Z3093 92) 124),(R Z5472 u86 86),(R u39 Z310 39)⟩,⟨Z1172,Z3795,(R (R Z7598 u44 44) u108 108),Z1172⟩,⟨Z2071,(R (R (R Z4784 u20 20) u84 84) u86 86),Z2071,Z2071⟩,⟨(R u113 Z2506 113),(R (R Z5019 u76 76) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2605 113),(R (R (R (R Z5086 u20 20) u78 78) u84 84) u126 126),(R u65 Z28 65)⟩,⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3451,(R (R Z6841 u44 44) u108 108),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z3976 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2235,(R Z4892 u126 126),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z2763 120),(R (R Z5118 u78 78) u90 90),(R u65 Z115 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z3572,(R (R Z6964 u44 44) u108 108),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨Z1818,(R (R Z4294 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u45 Z2336 45),(R (R (R Z4945 u20 20) u76 76) u84 84),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z2946,(R (R Z5192 u78 78) u126 126),(R u65 Z233 65)⟩,⟨(R Z988 u91 91),Z3684,(R (R (R Z7231 u44 44) u88 88) u108 108),(R Z988 u91 91)⟩,⟨Z1948,(R Z4744 u76 76),Z1948,Z1948⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z4977 u76 76) u126 126),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3181 u30 30),(R Z5667 u91 91),(R Z349 u103 103)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z3866,(R (R (R (R Z7672 u44 44) u88 88) u108 108) u128 128),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u120 Z2075 120),(R (R Z4794 u20 20) u84 84),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2513 113),(R (R Z5027 u76 76) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2616 113),(R (R Z5092 u78 78) u86 86),(R u65 Z34 65)⟩,⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3488,(R (R Z6864 u44 44) u108 108),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1749,Z4016,Z1749,Z1749⟩,⟨(R u45 Z2312 45),(R (R Z4911 u76 76) u78 78),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z125 65),(R u39 Z2807 39),(R (R Z5129 u78 78) u91 91),(R u65 Z125 65)⟩,⟨(R u16 Z792 16),Z3591,(R Z6977 u88 88),(R u16 Z792 16)⟩,⟨Z1825,(R (R Z4312 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u109 Z2356 109),(R (R (R Z4951 u20 20) u76 76) u84 84),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z2999,(R (R (R Z5358 u20 20) u84 84) u91 91),Z267⟩,⟨Z1108,Z3719,Z7269,Z1108⟩,⟨(R u39 Z2001 39),(R (R (R Z4752 u20 20) u78 78) u84 84),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2435,(R (R Z4985 u76 76) u90 90),Z2435,Z2435⟩⟩,⟨⟨(R u16 Z370 16),Z3234,Z5774,(R u16 Z370 16)⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),Z3875,(R (R Z7749 u44 44) u108 108),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R Z2159 u44 44),(R Z4828 u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2525 49),(R Z5041 u76 76),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2554 113),(R (R (R (R Z5075 u20 20) u78 78) u84 84) u90 90),(R u65 Z21 65)⟩,⟨(R (R Z405 u80 80) u88 88),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z6099 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1383 u28 28),Z3880,(R (R Z7777 u44 44) u108 108),(R Z1383 u28 28)⟩,⟨(R Z2185 u108 108),Z4861,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R u124 (R u120 Z2659 120) 124),(R (R Z5103 u78 78) u91 91),(R u65 Z63 65)⟩,⟨(R (R Z562 u76 76) u91 91),Z3533,Z6887,(R (R Z562 u76 76) u91 91)⟩,⟨Z1762,(R Z4084 u76 76),Z1762,Z1762⟩,⟨(R u109 Z2322 109),(R (R Z4920 u76 76) u78 78),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z2869 120),(R (R Z5163 u78 78) u126 126),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3620,(R (R Z7002 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1865 u108 108),(R Z4704 u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z4959 u76 76) u86 86),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u124 Z3080 124),(R (R Z5411 u20 20) u84 84),(R (R Z298 u78 78) u86 86)⟩,⟨Z1154,Z3763,(R (R Z7532 u44 44) u108 108),Z1154⟩,⟨(R u39 Z2037 39),(R Z4762 u78 78),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z5000 u76 76) u91 91) u126 126),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u49 Z2588 49),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u65 Z25 65)⟩,⟨Z472,Z3335,(R (R Z6757 u44 44) u108 108),Z472⟩,⟨(R u29 Z1566 29),Z3884,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2210 u44 44),Z4870,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u1 Z91 1),(R u113 Z2719 113),(R Z5109 u78 78),(R u1 Z91 1)⟩,⟨(R Z696 u30 30),Z3547,Z6913,(R Z696 u30 30)⟩,⟨(R Z1813 u103 103),(R (R Z4274 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2333 45),(R (R (R (R Z4940 u20 20) u76 76) u84 84) u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z5178 u78 78),(R (R Z191 u76 76) u84 84)⟩,⟨Z936,Z3680,(R (R (R Z7021 u44 44) u108 108) u128 128),Z936⟩,⟨(R u109 Z1905 109),(R (R Z4736 u76 76) u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z4966 u76 76) u90 90),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u79 Z328 79),(R u45 (R u29 Z3115 29) 45),Z5546,(R u79 Z328 79)⟩,⟨Z1193,Z3830,(R (R (R Z7645 u44 44) u88 88) u108 108),Z1193⟩,⟨(R u120 Z2072 120),(R (R (R Z4786 u20 20) u84 84) u90 90),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2509 113),(R Z5020 u76 76),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2613 113),(R (R (R Z5087 u20 20) u78 78) u84 84),(R u65 Z30 65)⟩,⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3455,(R (R Z6849 u44 44) u108 108),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z3980 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2236 u108 108),(R (R (R (R Z4905 u20 20) u76 76) u78 78) u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z2772 120),(R (R Z5121 u78 78) u90 90),(R u65 Z116 65)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z3574,Z6966,(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1819,(R (R Z4296 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u45 Z2337 45),(R (R (R Z4946 u20 20) u76 76) u84 84),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z261,Z2965,(R (R (R Z5322 u20 20) u84 84) u86 86),Z261⟩,⟨(R u29 Z1044 29),Z3688,(R (R Z7250 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨Z1973,(R Z4745 u76 76),Z1973,Z1973⟩,⟨(R u109 Z2420 109),(R Z4978 u76 76),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3182 u30 30),(R Z5701 u91 91),(R u16 Z361 16)⟩,⟨(R (R Z1199 u88 88) u95 95),Z3868,(R (R Z7734 u44 44) u108 108),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u120 Z2076 120),(R (R (R Z4797 u20 20) u84 84) u126 126),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2519 113),(R Z5028 u76 76),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2617 113),(R (R Z5095 u78 78) u86 86),(R u1 Z38 1)⟩,⟨Z512,Z3489,(R (R Z6865 u44 44) u108 108),Z512⟩,⟨Z1752,Z4024,Z1752,Z1752⟩,⟨(R u109 Z2313 109),(R (R Z4912 u76 76) u78 78),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z2815 120),(R (R (R Z5136 u78 78) u91 91) u126 126),(R u65 Z126 65)⟩,⟨(R u16 Z795 16),Z3593,(R (R Z6981 u88 88) u128 128),(R u16 Z795 16)⟩,⟨Z1828,(R Z4332 u86 86),Z1828,Z1828⟩,⟨(R u109 Z2357 109),(R (R Z4952 u76 76) u86 86),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3018,(R (R Z5377 u20 20) u84 84),Z277⟩,⟨(R Z1119 u30 30),Z3721,(R (R Z7272 u44 44) u108 108),(R Z1119 u30 30)⟩,⟨Z2030,(R (R Z4753 u78 78) u86 86),Z2030,Z2030⟩,⟨(R u16 Z2455 16),(R (R (R Z4989 u76 76) u90 90) u126 126),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z380,Z3235,Z5778,Z380⟩,⟨(R u29 Z1255 29),Z3876,(R (R Z7750 u44 44) u108 108),(R u29 Z1255 29)⟩,⟨Z2171,(R Z4831 u90 90),Z2171,Z2171⟩,⟨(R u49 Z2526 49),(R Z5042 u76 76),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2556 113),(R (R (R (R Z5076 u20 20) u78 78) u84 84) u91 91),(R u65 Z22 65)⟩,⟨(R u65 Z434 65),(R (R Z3263 u95 95) u125 125),(R Z6231 u128 128),(R u65 Z434 65)⟩,⟨Z1386,Z3881,(R (R Z7778 u44 44) u108 108),Z1386⟩,⟨(R Z2186 u108 108),Z4863,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z2660 120),(R Z5105 u78 78),(R u65 Z64 65)⟩,⟨Z567,Z3540,Z6892,Z567⟩,⟨(R u39 Z1770 39),(R (R (R Z4126 u20 20) u78 78) u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R (R Z4937 u20 20) u76 76) u84 84) u86 86),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z159,(R u120 Z2872 120),(R Z5164 u78 78),Z159⟩,⟨(R Z906 u20 20),Z3671,Z7004,(R Z906 u20 20)⟩,⟨(R Z1868 u108 108),Z4708,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u45 Z2385 45),(R (R Z4960 u76 76) u86 86),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R u124 (R u92 Z3082 92) 124),(R Z5464 u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1155,Z3793,(R (R (R Z7551 u44 44) u108 108) u128 128),Z1155⟩,⟨Z2043,(R (R Z4766 u78 78) u126 126),Z2043,Z2043⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z5014 u76 76),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u49 Z2591 49),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u65 Z26 65)⟩,⟨Z475,Z3337,(R (R (R Z6822 u44 44) u88 88) u108 108),Z475⟩,⟨(R u29 Z1568 29),Z3885,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2211 u44 44),Z4883,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u1 Z100 1),Z2734,(R (R Z5113 u78 78) u126 126),(R u1 Z100 1)⟩,⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z3566,Z6950,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨(R Z1814 u103 103),(R (R Z4276 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2334 45),(R (R (R Z4942 u20 20) u76 76) u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z5181 u78 78) u126 126),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z959 u20 20),Z3682,Z7022,(R Z959 u20 20)⟩,⟨(R Z1920 u103 103),(R (R Z4738 u76 76) u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u109 Z2409 109),(R Z4970 u76 76),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u79 Z331 79),(R u45 (R u29 Z3121 29) 45),(R Z5612 u90 90),(R u79 Z331 79)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z3854,(R (R (R Z7653 u44 44) u88 88) u108 108),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u120 Z2073 120),(R (R Z4789 u20 20) u84 84),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2510 113),(R Z5022 u76 76),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2614 113),(R (R Z5088 u78 78) u86 86),(R u65 Z31 65)⟩,⟨(R (R Z509 u76 76) u90 90),Z3456,(R (R Z6856 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3986 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2306 45),(R (R (R Z4906 u76 76) u78 78) u86 86),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2785 u86 86) u126 126),(R (R (R Z5125 u78 78) u90 90) u126 126),(R u65 Z117 65)⟩,⟨(R u16 Z788 16),Z3575,(R Z6970 u128 128),(R u16 Z788 16)⟩,⟨Z1821,(R (R (R Z4306 u20 20) u84 84) u126 126),Z1821,Z1821⟩,⟨(R u45 Z2338 45),(R (R (R Z4947 u20 20) u76 76) u84 84),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z262,(R u124 Z2986 124),(R (R Z5335 u20 20) u84 84),Z262⟩,⟨Z1099,Z3715,Z7254,Z1099⟩,⟨Z1976,(R (R Z4749 u76 76) u126 126),Z1976,Z1976⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z4981 u76 76) u90 90),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨(R u16 Z364 16),(R Z3183 u30 30),Z5760,(R u16 Z364 16)⟩,⟨Z1204,Z3873,(R (R Z7741 u44 44) u108 108),Z1204⟩,⟨(R u45 Z2084 45),(R Z4803 u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2521 113),(R Z5036 u76 76),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2651 u20 20) u56 56),(R (R Z5096 u78 78) u86 86),(R u1 Z43 1)⟩,⟨Z522,Z3491,(R (R Z6866 u44 44) u108 108),Z522⟩,⟨Z1759,Z4028,Z1759,Z1759⟩,⟨(R u109 Z2314 109),(R (R Z4914 u76 76) u78 78),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z2818 120),(R (R Z5137 u78 78) u91 91),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3594,(R (R Z6994 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,Z4556,Z1831,Z1831⟩,⟨(R u109 Z2360 109),(R (R (R Z4954 u76 76) u86 86) u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z286,(R u124 Z3026 124),(R (R Z5385 u20 20) u84 84),Z286⟩,⟨(R Z1120 u30 30),Z3741,(R (R Z7275 u44 44) u108 108),(R Z1120 u30 30)⟩,⟨(R u39 Z2032 39),(R (R Z4755 u78 78) u90 90),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2456 u44 44),(R (R Z4990 u76 76) u90 90),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3237,(R Z5781 u126 126),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,Z3877,(R (R (R Z7753 u44 44) u108 108) u128 128),Z1315⟩,⟨Z2180,(R Z4832 u90 90),Z2180,Z2180⟩,⟨(R u49 Z2529 49),(R (R Z5045 u76 76) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9885 ok9885)
