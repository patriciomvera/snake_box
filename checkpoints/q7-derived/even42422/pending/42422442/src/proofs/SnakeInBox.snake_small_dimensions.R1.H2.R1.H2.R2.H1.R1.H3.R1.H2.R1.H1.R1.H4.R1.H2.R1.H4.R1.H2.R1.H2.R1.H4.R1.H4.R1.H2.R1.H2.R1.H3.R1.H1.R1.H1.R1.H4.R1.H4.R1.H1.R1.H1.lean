import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 85767141687312) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7084360467899201519662) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 9195012228) (lf 3211631) (lf 9195012228) (lf 9195012228)) (node (lf 93091568025198314593337380) (lf 116556286296080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197556295) (lf 1135017065582280776) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 8781478916191355863048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422740499) (lf 13690830883) (lf 3422740499) (lf 3422740499)) (node (lf 1007677) (lf 12080234548) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151174) (lf 747682759690207244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 7969885230639977381902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095703) (lf 1135014320159031342) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 6715389547731715719196) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 936838892849070116) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9002947957855609290808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 864785690750451728) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 95665565319214) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1130533263338471512) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 117658213859356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632502292552) (lf 138546787582030) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125))) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (node (lf 1400987) (lf 139650191573046) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 1130537656284774412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 9002839852772854530070) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 319523) (lf 109959216431139) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 7379481342685233922078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 1130512369261789222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 9003074065242245660740) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 954862082686615568) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 7822320306140008218676) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 1130537662861443182) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 1335312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 10604183582) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 8781478918390379118604) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044239291965446) (lf 900806791725080606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 138551887888456) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 1071941932995690510) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 138546787237955) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 918821193455861790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 1130522266074546232) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 9076870070726705397868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 4362444817) (lf 1135012667535654928) (lf 4362444817) (lf 4362444817)) (node (lf 130305886871693) (lf 9372080996614564446262) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590572) (lf 7674584199774221926408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95668115988618) (lf 10469531676) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704738771141) (lf 1130517864806744072) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 9076473702282449567758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 123159530176596) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 7674728331454972461094) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319497) (lf 12080021520) (lf 319497) (lf 319497)) (node (lf 40136939708425) (lf 7527082324569524437036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1044942876092203076) (lf 1925315) (lf 1925315)) (lf 3457321)))) (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 1144000075715018768) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1130522267685158992) (lf 15906676901) (lf 15906676901))) (node (node (lf 13422895238) (lf 3482023) (lf 13422895238) (lf 13422895238)) (node (lf 134702591025331) (lf 138546787581968) (lf 134702591025331) (lf 134702591025331)) (node (lf 100948774286038799349235726) (lf 1008916275747618888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324271) (lf 7674728314962298044424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 1597518) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 12080578612) (lf 1564861) (lf 1564861)) (node (lf 122610110881943) (lf 882790748511567884) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421687) (lf 8781623034677966864398) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8191210140077751713934) (lf 107214463942708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 9297978754052024352796) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 1130531060825522212) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 9002983986652628320312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 1135001672419213328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1062977065811017832) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 139648446742556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 1144030862041350228) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958097) (lf 6789140486433576091660) (lf 1958097) (lf 1958097))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 116561118134336) (lf 4362575925) (lf 4362575925)) (node (lf 66526963769431) (lf 747682759824424974) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440164409) (lf 6789149506826970382372) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1368227) (lf 112163272900684) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 9297942726354516951070) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321433) (lf 1130522264866586662) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 8560262136579375169606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 918834384642424848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710733) (lf 8265105214304626065460) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 6789032397843495747592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 107213926793232) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 98967589650476) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 1130485978969063432) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 7969930265536739541004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 778323) (lf 747682760227078164) (lf 778323) (lf 778323)) (node (lf 68727329366077) (lf 7969930278730879074340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005338427527) (lf 116561319755860) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 954849990474891294) (lf 118210990497927) (lf 118210990497927)) (node (lf 942147) (lf 1130533261190987832) (lf 942147) (lf 942147)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 963880277192015888) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 9298113881832055013440) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 9002749773083725561864) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 112161863598126) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 1130531058946473992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 8781388847497343172622) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279055281468424212) (lf 107213927415852) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114341567) (lf 123159664394326) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1130533258909286422) (lf 1663131) (lf 1663131)) (node (lf 2089213) (lf 7305793459875714990136) (lf 2089213) (lf 2089213))) (node (node (lf 7046750217) (lf 13690830864) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 7527172396562072010796) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1071964473856475204) (lf 1876069) (lf 1876069)) (lf 3473717)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 86866653331472) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 864786794020339758) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 1130533262801600592) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 94568469331996) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523155985) (lf 112158239735884) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503516619794991923246) (lf 7969885227341442498568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 109963377180726) (lf 2056381) (lf 2056381)) (node (lf 135804116164807) (lf 936833944040112140) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 7674584206371291693076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075613) (lf 105558351306816) (lf 15101075613) (lf 15101075613)) (node (lf 1630403) (lf 1144000075715428380) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 1130534359360454692) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 9076897063737167347768) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 900815587817930768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 9372080992216517935150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1099005862830047336) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 9371954913417183887446) (lf 123159329734856) (lf 123159329734856)) (node (lf 1908945) (lf 6789149493632830849036) (lf 1908945) (lf 1908945))) (node (node (lf 954862087049461892) (lf 107212853329948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074925) (lf 138551351017536) (lf 4094074925) (lf 4094074925)) (node (lf 66526426865737) (lf 1130511268139532302) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 9002758795676143108132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414894044026257412) (lf 1135019269370642508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7527091324072197799966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 1130533259983028262) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 385069) (lf 100063611633680) (lf 385069) (lf 385069)) (node (lf 59928551661581) (lf 7896071254737473241142) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 7674485120582419595272) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 112155286855696) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 1130494775062216712) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 9076842996352382992396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 819742003734659206) (lf 1135014319085289502) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 139651667968076) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 1711436586065690684) (lf 9002947946860493013028) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1035923583015338118) (lf 1144037463741677664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 1008893186003435550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 1144024264971190288) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1135012667536113728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 7969741112153366380552) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115288719541) (lf 123156980039726) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 7231952417295469838350) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345237) (lf 900815593925050414) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 15033368672) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045)) (node (lf 2089153) (lf 7969885253729721565240) (lf 2089153) (lf 2089153))) (node (node (lf 3825508361) (lf 15033171984) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 7822338316140471222316) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 936857584546742342) (lf 7852630117) (lf 7852630117)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 7315234829) (lf 1134993975837704208) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 7896107279136445759534) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1130538760359821392) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 109961632350236) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 1008923970718318670) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 8560226073697495678984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 1335416) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 117659958689846) (lf 2056383) (lf 2056383)) (node (lf 8191327264458147414166) (lf 1062934733606715404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 9076861015148939018260) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 123158188507292) (lf 918844280247222307) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943860034904130) (lf 774706002561171486) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 1130504672680280102) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7969930296323065118788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 1135002771930857488) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 7822284277342989189172) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 10603839518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 138002668584987) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 7674674273965792755724) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509781) (lf 1044920335231418382) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 810742502000967812) (lf 117653516173379) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 819742001653530654) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 9076843033735778336848) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 385041) (lf 105558351282192) (lf 385041) (lf 385041)) (node (lf 114912724082885) (lf 1144014369366589494) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 6125057697579801018376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 117660831105040) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 123156845821996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063486623764) (lf 1130511267736879112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 112434528969722038816768052) (lf 6789068429939049660430) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 983118) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 69826975227999) (lf 9076861023945032040484) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3825524773) (lf 10469212176) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 7084333445201925619756) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 972885277557686299) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 117653516173328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 918844283200045128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 7305739390291907379208) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 100067638165556) (lf 12886417590) (lf 12886417590)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827109511223) (lf 8560117990604973473806) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 107214061289518) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 17046683768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 882795697320525860) (lf 14832738461) (lf 14832738461)) (node (lf 16980385985) (lf 9076689898154307928120) (lf 16980385985) (lf 16980385985))) (node (node (lf 860217) (lf 774704900767711248) (lf 860217) (lf 860217)) (node (lf 57729259970569) (lf 9371864818334892130348) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1044943975603830854) (lf 7852564517) (lf 7852564517)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 954848888546885648) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 9371756733043346669614) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3244399) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568007182266614972436) (lf 1135023662652096528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 43435743043599) (lf 1144024264971239496) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 9002839845076273135624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570224147) (lf 13690830915) (lf 5570224147) (lf 5570224147)) (node (lf 516123) (lf 116560312827956) (lf 516123) (lf 516123)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113039213253971786519593014) (lf 9076689875064563744782) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14966579351) (lf 1144009973803499566) (lf 14966579351) (lf 14966579351)) (node (lf 1581241) (lf 7527046286976412385308) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 1130517866685792292) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 9076734934150581715000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 900814488306286608) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 1144009971320078382) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 1130534362850115672) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759956) (lf 123155772080156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553310987325458780586000) (lf 1144052852273938510) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040960209) (lf 7969633027961332547596) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 109964048269376) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 1130538755796418572) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 9076626829067826954262) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 352291) (lf 1135017065582231619) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 783713201815928862) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818520) (lf 936839992360697894) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178765) (lf 9076861041537218084932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 98964099989520) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 98964100202548) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130538762373087342) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707914) (lf 548880) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 123159866687700) (lf 1130534357884059662) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056435) (lf 7674737337554715590692) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 138551552344142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 86869472296990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843843) (lf 1044936279022436408) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 9076897092324469669996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 532497) (lf 1144019866924613648) (lf 532497) (lf 532497)) (node (lf 130306155323589) (lf 918839882334961728) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 7969732104954111623176) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95668115988614) (lf 13087506460) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543159) (lf 100067235512366) (lf 4362543159) (lf 4362543159)) (node (lf 119311307415701) (lf 972862740790706184) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 14228062292) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403)) (node (lf 17114783983) (lf 7969930279830390702118) (lf 17114783983) (lf 17114783983))) (node (node (lf 860199) (lf 12214255632) (lf 860199) (lf 860199)) (node (lf 48933703852103) (lf 9297978762848117375020) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1130531062973005892) (lf 1990851) (lf 1990851)) (lf 3309873)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 783713199668314128) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 819750797746552878) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547845) (lf 1044949473161969744) (lf 16443547845) (lf 16443547845))) (node (node (lf 13422895236) (lf 3195253) (lf 13422895236) (lf 13422895236)) (node (lf 99517816152213) (lf 139646433427472) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929465358) (lf 1135017065582624840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 7969876220142187741192) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 135804250415303) (lf 1130511268005314572) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 9002983963562884136974) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12953313437) (lf 100060793167926) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 7527172387765978988572) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 1062939682415673380) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 9076770962947600744504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 810743593928343568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769540) (lf 1008901982096457774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 9372081013107238862932) (lf 14027432137) (lf 14027432137)) (node (lf 1941737) (lf 7305649320498383061004) (lf 1941737) (lf 1941737))) (node (node (lf 117110136283269) (lf 783715955829489692) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882121) (lf 1130494775464869902) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 7674593222366639472676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 9371729702649489375262) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 8781623065464292442182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 100060793061392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 1008905280631341108) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 95668450738192) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642742935) (lf 100067101294636) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158293) (lf 738675560167014408) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 8707800028486463782924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 123158993305676) (lf 16980091037) (lf 16980091037)) (node (lf 778315) (lf 1130504671472320532) (lf 778315) (lf 778315)) (node (lf 1711436586065756268) (lf 8560226089090658467876) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005875298439) (lf 1135023667417153620) (lf 127005875298439) (lf 127005875298439)) (node (lf 127007083520135) (lf 9371900839435329765406) (lf 127007083520135) (lf 127007083520135)) (node (lf 106994141370981130044981282) (lf 1130534360702631992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 1008916274136809488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 963875881427320896) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 13087637548) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023605) (lf 11677581358) (lf 66524816023605) (lf 66524816023605)) (node (lf 8117540287063797563540) (lf 1062934733338279944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 6789149494732342476814) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279055281468424204) (lf 1135014320024813612) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12819292335) (lf 14362280022) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 1130534358420930582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833121) (lf 7674728341350577111096) (lf 17114833121) (lf 17114833121))) (node (node (lf 466981) (lf 638992) (lf 466981) (lf 466981)) (node (lf 48933166964745) (lf 900814488709169196) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 954849988058529808) (lf 7315234859) (lf 7315234859)) (node (lf 119310502125705) (lf 9298023799943902789678) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 1071971070926241872) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 95667980976156) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 954875279242330188) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 1130517865075179532) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 9002839851673342902292) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12886196380) (lf 107215269249088) (lf 12886196380) (lf 12886196380)) (node (lf 1663171) (lf 1134992876326813724) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 1130537657895387172) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 95662746484752) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 819754093462863924) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1130537662458789992) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1135030259722158176) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 7969741114352389636108) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7822230220957683957892) (lf 107212853674012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 139650862661696) (lf 4094074909) (lf 4094074909)) (node (lf 66526963769417) (lf 1130512367651176462) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 7305739405685070168100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413499013) (lf 1144026468625399884) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 819741998834958366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 1071947981182058534) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 9002983999846767853648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362461229) (lf 1135007169977434128) (lf 4362461229) (lf 4362461229)) (node (lf 12249124497688531386436) (lf 864791192066850870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 7969633025762309292040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 112163272884240) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 11543363628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 828747552714588168) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 8781713105571002810380) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963857191810515078) (lf 1144001175226966046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 14227767374) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 16980549869) (lf 9076734923155465437220) (lf 16980549869) (lf 16980549869))) (node (node (lf 1035927981061849222) (lf 138546787582019) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 1134993975838441502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 963882476215304208) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1144019866925072448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 8560036922513145774088) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 12214362166) (lf 5435957261) (lf 5435957261)) (node (lf 105565532897460) (lf 11677925422) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834291348) (lf 1098963530357309448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 7305739393590442262542) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14832345229) (lf 918829992434565166) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 138553498501216) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1130494776941264932) (lf 16980353237) (lf 16980353237)) (node (lf 17114603713) (lf 8560181064089500958776) (lf 17114603713) (lf 17114603713))) (node (node (lf 7046897701) (lf 983056) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 8265060173910305767468) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 1144001175226662928) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 7822338317239982850094) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986864231) (lf 1044953871208480856) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 112160655638556) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 117655797940302) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 8560262102494514708488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 983107) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466539) (lf 123157516910646) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 1130533258238197772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 7674584207470803320854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15033958558) (lf 918844288233209928) (lf 15033958558) (lf 15033958558)) (node (lf 97926090784102505085681668) (lf 7895981169550786134046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 882796796832153638) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 1144009971319816208) (lf 61026049810447) (lf 61026049810447)) (node (lf 99740291179273090748661770) (lf 864790092555223092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 1130537662727225452) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 116558836432926) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 698134917183275016) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 7969822179145682452492) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 878297595452440606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107741) (lf 117661166649416) (lf 8389107741) (lf 8389107741)) (node (lf 119311441764553) (lf 1130531059349127182) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 8707691955289546227748) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682631049378) (lf 117660831105102) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834057990151) (lf 9297978755151535980574) (lf 47834057990151) (lf 47834057990151)) (node (lf 876645) (lf 1130511270958104632) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 9076861048134287851600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 4362461201) (lf 954868679756480528) (lf 4362461201) (lf 4362461201)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 6789140484234552836104) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 13087211536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 11543707692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 891797947497889800) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 6789077437138304417806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 16912449614) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 1130504671606538262) (lf 1827019) (lf 1827019)) (node (lf 69826975227967) (lf 7674674288259443916838) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2617548809) (lf 10603446288) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547)) (lf 3227943))) (node (node (node (lf 1140924423) (lf 3244397) (lf 1140924423) (lf 1140924423)) (node (lf 1482805) (lf 8053702672) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 954873077803106376) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 7674674271766769500168) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (node (lf 12886417588) (lf 105565196386356) (lf 12886417588) (lf 12886417588)) (node (lf 65426915254295) (lf 1130484879725854732) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440148023) (lf 8781478919489890746382) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 139654889193596) (lf 12953575609) (lf 12953575609)) (node (lf 16980353181) (lf 1130511269615927332) (lf 16980353181) (lf 16980353181)) (node (lf 1843393) (lf 7969930289725995352120) (lf 1843393) (lf 1843393))) (node (node (lf 860169) (lf 783712100156669968) (lf 860169) (lf 860169)) (node (lf 57730333810761) (lf 1135001672419491884) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 85769960259600) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 7084369475098456277038) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 123153356161040) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197556239) (lf 954873080219074632) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 9076626821371245559816) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 117659824472116) (lf 1007679) (lf 1007679)) (node (lf 135804250415315) (lf 828747552983023628) (lf 135804250415315) (lf 135804250415315)) (node (lf 113038991888536552793096246) (lf 7969930266636251168782) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095695) (lf 1144021519413788718) (lf 12819095695) (lf 12819095695)) (node (lf 1597507) (lf 774704905868115996) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 1130522264732368932) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 8560262128882793775160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 918828887084204048) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 8265096203806836424750) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 10469965852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396576851988690042896) (lf 1008922872817385556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958121) (lf 6789068428839538032652) (lf 1958121) (lf 1958121))) (node (node (lf 99516339626117) (lf 17046683715) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 112163071557696) (lf 2056347) (lf 2056347)) (node (lf 53332287348821) (lf 1130485979371716622) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 7969930271034297679894) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 417827) (lf 1144024264971190339) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 8264925058224903012382) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556818512) (lf 1130517866820010022) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195149) (lf 7969930297422576746566) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 1135006070465789968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 1144013269854961716) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1130538762775740532) (lf 7315742795) (lf 7315742795))) (node (node (lf 7527046286980775231620) (lf 1597456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 1130484879457419272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 9076626823570268815372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 107212987547678) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 123159866687688) (lf 1130537656418992142) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 8707755005684329529380) (lf 2056427) (lf 2056427))) (node (node (lf 100617059360903) (lf 139646433083459) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 1134993975838097438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843811) (lf 1130531062167699512) (lf 843811) (lf 843811)) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474180087824) (lf 109956397858832) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 114912724033677) (lf 105561169969216) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484331) (lf 8560027915313891016712) (lf 16980484331) (lf 16980484331))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 1130522262853320712) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 7305649321597894688782) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 94568939372588) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 1044920335768289302) (lf 1728667) (lf 1728667)) (node (lf 17114718431) (lf 8560262118987189125158) (lf 17114718431) (lf 17114718431))) (node (node (lf 3825524745) (lf 12885426192) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874311) (lf 864785691690139692) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1062957274601717828) (lf 1990819) (lf 1990819)) (lf 3277107)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 15772016811) (lf 810734797835190288) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 9371765740242601426990) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 1144052852273938448) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 1144024264971583560) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 8560172030501967134728) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 139650057355316) (lf 1548459) (lf 1548459)) (node (lf 119311441649815) (lf 891797947766325260) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 9076770939857856561166) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15100797085) (lf 107214598160438) (lf 15100797085) (lf 15100797085)) (node (lf 680003) (lf 900805692616146972) (lf 680003) (lf 680003)) (node (lf 8523604047) (lf 1130533259848810532) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 9076861034940148318264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3162451) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 819750793317302288) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7969930299079227113608) (lf 9298167915131978907694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1071984265065775208) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 95668115193886) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 1008923972329013334) (lf 15101206733) (lf 15101206733)) (node (lf 15906709713) (lf 7674584201973245181964) (lf 15906709713) (lf 15906709713))) (node (node (lf 954848892909928580) (lf 878297595318222876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 1130504671069667342) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077753) (lf 7969741127546529169444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 112163273244748) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 810734799580200990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305049) (lf 1130531060959739942) (lf 15101305049) (lf 15101305049)) (node (lf 3457297) (lf 9076770970644182138950) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 954863182198259728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 9298167918430513791028) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 7969624018563054534664) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 107214061027344) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 1130493675550572552) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 9076770938758344933388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 86869472206878) (lf 118209782210711) (lf 118209782210711)) (node (lf 9298023808193998979228) (lf 13691191372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12765696389844098957338) (lf 1130517865612050452) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 14020088513050675347516) (lf 8707800041680603316260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 819750800901554310) (lf 1135024762163740739) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 8265105202209998159902) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 109959216431120) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 9371909865326282195008) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 7231871349203642138632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957263) (lf 11677491246) (lf 5435957263) (lf 5435957263)) (node (lf 8120639541) (lf 116559910174766) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406036) (lf 1130533257969762312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 7674593210272011567118) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10537312397) (lf 1144021519279570988) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 138552827412566) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 17114833089) (lf 9076680890955053170744) (lf 17114833089) (lf 17114833089))) (node (node (lf 303113) (lf 14227767312) (lf 303113) (lf 303113)) (node (lf 57729259986953) (lf 900814491527741484) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 1008893184392282128) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 900815588220796974) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 1130534362313244752) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3309943) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 98966515908636) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 1008922871206674510) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 9076689871766028861448) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 1044920335097200652) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 9002983966861419020308) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15033680028) (lf 954868679756505152) (lf 15033680028) (lf 15033680028)) (node (lf 1728707) (lf 9372080982320913285148) (lf 1728707) (lf 1728707)) (node (lf 15101321375) (lf 1130538757407031332) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 3154436111) (lf 1008901980485435408) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443753096) (lf 7527136372163099492404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258007) (lf 109961766567966) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933395) (lf 1144037459111116896) (lf 5704933395) (lf 5704933395)) (node (lf 7986913395) (lf 7231952416195958210572) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 1135014318951071772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107765) (lf 112163608428616) (lf 8389107765) (lf 8389107765)) (node (lf 12691792317210438565960) (lf 936833944174329870) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13872496543863466033208) (lf 7674674287159932289060) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229502117) (lf 116553870327875) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 7822239229252087496734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843417) (lf 1130534359494672422) (lf 1843417) (lf 1843417)) (node (lf 3326229) (lf 9076770976141740277840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 3154485265) (lf 1144014369366392848) (lf 3154485265) (lf 3154485265)) (node (lf 12248998395249496195084) (lf 9371810780636921724982) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 13086867472) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308436063486623812) (lf 1130504670667014152) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 68727329169461) (lf 9076861010750892507148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 1144021518340046878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 14362001486) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 8560262117887677497380) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 138551552344184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1144001175227400222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 112158239719440) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 918844280381472840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 9002758780282980319240) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 12886237248) (lf 5435957257) (lf 5435957257)) (node (lf 105565532897460) (lf 138550143057966) (lf 105565532897460) (lf 105565532897460)) (node (lf 1761367) (lf 1130537656016338952) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7674674275065304383502) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 918841538044854318) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 139653010145376) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 828752501791981604) (lf 14832803997) (lf 14832803997)) (node (lf 2072801) (lf 8781541992974418231352) (lf 2072801) (lf 2072801))) (node (node (lf 7046733833) (lf 16912449552) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 918828890037256236) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 972886381565771846) (lf 7315693605) (lf 7315693605)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 783720896249823248) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 9371864819434403758126) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 1130531064315183192) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 3506553) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 10469621788) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 1144031961552699470) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 9076861008551869251592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645083369476) (lf 1597560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 12214796342) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 1071941932861472780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 7305739397988488773654) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15033958556) (lf 109956397858883) (lf 15033958556) (lf 15033958556)) (node (lf 97926681079912863791333380) (lf 6641611579735509680158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 9002947964452679057476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 864790088797028368) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1108015261108060268) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907278172292) (lf 3539327) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091751) (lf 117658348077086) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 8560117989505461846028) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 878300893987373086) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 123158724870216) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509769) (lf 1062934733740933134) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 8781478931584518651940) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 8053702723) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848834) (lf 9371765731446508404766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 1130512370469748792) (lf 942181) (lf 942181)) (node (lf 3293463) (lf 9076861052532334362712) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 532525) (lf 1008911876090232848) (lf 532525) (lf 532525)) (node (lf 130305886871749) (lf 1008906380142968886) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 7231862342004387381256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86871016292486) (lf 139651063988240) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 134704738771155) (lf 1130512367248523272) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 7305586271203111387150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 878300894926897196) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 17046683726) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046750245) (lf 11543085072) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 783720898397323308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 972885279906660420) (lf 1892515) (lf 1892515)) (lf 3309863))) (node (node (node (lf 4899086345) (lf 3309933) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864341) (lf 138546787237904) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523106831) (lf 963880277192065096) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 7969822176946659196936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 13422362691) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 65426781003799) (lf 738675560435449868) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 9002839848374808018958) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399822) (lf 107214061633582) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581247) (lf 6715326497336932417564) (lf 1581247) (lf 1581247)) (node (lf 9298167940976408625308) (lf 891802896575283236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139654889996480) (lf 8560226100085774745656) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 7046897673) (lf 819740897712504848) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852041) (lf 1135001672419835948) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 11611234443) (lf 1134992876326060048) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 819750794927980590) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 972891879123910736) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3309935) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 1144037459110920208) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028197523471) (lf 9298113886230101524552) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 7305793433487435923464) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 639043) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748119) (lf 1130504670935449612) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 8560226076996030562318) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14966579343) (lf 864790088998453300) (lf 14966579343) (lf 14966579343)) (node (lf 565315) (lf 9371720694350722990108) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 8781623057767711047736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 94566053412880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 9371900848231422787630) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1130538760896692312) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3416479) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 138548935098396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 9298167936022699835476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040927441) (lf 7969669056758351577100) (lf 16040927441) (lf 16040927441))) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 12885540928) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348809) (lf 738675560569667598) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295481) (lf 9076861016248450646038) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 112155421147203) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 783713204634501150) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556769360) (lf 972868789379727398) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3293529) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 900819985864507408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 8265096207105371308084) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 107212987154448) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418983) (lf 95669054717996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 698140414741495816) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 954870333990141982) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 123159866671304) (lf 1130538755930636302) (lf 123159866671304) (lf 123159866671304)) (node (lf 2072701) (lf 8781541981979301953572) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 139651063988302) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1144001175227056158) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1062950677531951160) (lf 942187) (lf 942187)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 954873077803057168) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 954868682172563520) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 8781388844198808289288) (lf 15906726093) (lf 15906726093))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 109962840309806) (lf 8120639543) (lf 8120639543)) (node (lf 134704470204565) (lf 1044920334828765192) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 7674584203072756809742) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279038238836817932) (lf 107213927071788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 139652204838996) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 9076861025044543668262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046897703) (lf 13422362640) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453641) (lf 8265006130714777223212) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 1130533261996294212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 819741997224149008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 8265006131814288850990) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1062963871671484496) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3162487) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 86871887822876) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 963882476215320652) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 7674737322161552801800) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 105565330604086) (lf 1548443) (lf 1548443)) (node (lf 135804250415255) (lf 1130512367516958732) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 9076861011850404134926) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15101075615) (lf 918839882200670272) (lf 15101075615) (lf 15101075615)) (node (lf 1614019) (lf 1134992876326469660) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 1071946881670430756) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 9003083065844430651448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3293523) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 864786790262095888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 1144009971320422446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 9298167937122211463254) (lf 15101206729) (lf 15101206729)) (node (lf 1941713) (lf 8781388846397831544844) (lf 1941713) (lf 1941713))) (node (node (lf 954862087519248530) (lf 918841536836894748) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389140541) (lf 12885884992) (lf 8389140541) (lf 8389140541)) (node (lf 66526963769429) (lf 882790748645785614) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 8560036937906308562980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9371756724247253647390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843421) (lf 1062940781927301158) (lf 1843421) (lf 1843421)) (node (lf 3522833) (lf 9076861042636729712710) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1008906378532012048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 864791189248278582) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 6789041405042750504968) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863553039) (lf 107214463729680) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968320663) (lf 109962706092076) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 747682759421771784) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 9003056020057410568204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145159) (lf 107212987891742) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1130522263658627092) (lf 1827037) (lf 1827037)) (node (lf 1711436586065756220) (lf 8781587017975575740452) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1035927981531652258) (lf 1144037461594194016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 9371909846634584522782) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 1135017065582231568) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 9298167925027583557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 7674593206973476683784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140957193) (lf 12080930868) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 117659421818926) (lf 8120705081) (lf 8120705081)) (node (lf 9002984002601856041108) (lf 1071941932593037320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 7969741115451901263886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12684861589) (lf 810743601377476654) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 139652339056726) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1130538756467507222) (lf 15101305037) (lf 15101305037)) (node (lf 2089185) (lf 7674737348549831868472) (lf 2089185) (lf 2089185))) (node (node (lf 860197) (lf 14362001424) (lf 860197) (lf 860197)) (node (lf 48933703852101) (lf 918828887218683948) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 1130538759554515012) (lf 7047258181) (lf 7047258181)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 86869471903760) (lf 7315234853) (lf 7315234853)) (node (lf 119311039013061) (lf 7822320302841473335342) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 1130537660848177232) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412305) (lf 1144030862041055310) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 7969930263337716285448) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 983075) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 1130531059214909452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 9003056024455457079316) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 123158188507292) (lf 105561169879104) (lf 123158188507292) (lf 123158188507292)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 828753601303609382) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 95665565057040) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 864790089736650804) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1071986464089030764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 112160789856286) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 85221278965768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7305739392490930634764) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 13422411848) (lf 4094009373) (lf 4094009373)) (node (lf 12691900403601495457864) (lf 1130517865209397262) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 13872496542763149099064) (lf 7969822192339821985828) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125906229436549) (lf 116561319460942) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 1843409) (lf 1130537658029604902) (lf 1843409) (lf 1843409)) (node (lf 3162391) (lf 9003056057440805912656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 918839882200645648) (lf 532527) (lf 532527)) (node (lf 12249124497688531386380) (lf 100063611830326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68726792478797) (lf 6789077433839769534472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911371) (lf 116561319460880) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 117659287601196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544182333624451366932) (lf 882790748243132424) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 112434676557187077582389332) (lf 9076897039547911536652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 15033172046) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 319525) (lf 1144052856904466556) (lf 319525) (lf 319525)) (node (lf 1035945575395639430) (lf 9372080983420424912926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1144026463994478608) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 7822338331533634011208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 7231952413996934955016) (lf 16980484301) (lf 16980484301))) (node (node (lf 10035389073414974177288) (lf 12885450816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416630964) (lf 139649654702126) (lf 12416630964) (lf 12416630964)) (node (lf 65426915254343) (lf 1130538755527983112) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511255) (lf 7969822180245194080270) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414155484147122316) (lf 95668451000366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 16912449656) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1130504672546062372) (lf 16980353229) (lf 16980353229)) (node (lf 2072769) (lf 9002902921859335503928) (lf 2072769) (lf 2072769))) (node (node (lf 466953) (lf 17046683664) (lf 466953) (lf 466953)) (node (lf 48933166948361) (lf 9298077842039919706156) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1130522267014070342) (lf 7852564549) (lf 7852564549)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 819749693805658128) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 954858784151945262) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1062968269717995608) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 123153356161102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 6789041407241773760524) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516339626131) (lf 16912769148) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 138550679928886) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 1130534357749841932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 7969822184643240591382) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 109964249645128) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 6715398556030482104350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 891803996086911014) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 8560262135479863541828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 98961281417232) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 7527172400960118521908) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 1130538762238869612) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 116561319460899) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 878301993499017246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 13422755912) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 1130533258372415502) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 9002839860469435924516) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682161262724) (lf 13087211598) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 900806794946347038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 1130517868027969592) (lf 876647) (lf 876647)) (node (lf 3326231) (lf 9076861061328427384936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 368657) (lf 105561169854480) (lf 368657) (lf 368657)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 7305649318299359805448) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 139649520484396) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007239381) (lf 936833943771676680) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 7969669057857863204878) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302683) (lf 918828887084204067) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 117661971955796) (lf 8523341871) (lf 8523341871)) (node (lf 1826971) (lf 1130512368188047382) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 9002839861568947552294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 466983) (lf 11677319184) (lf 466983) (lf 466983)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1130522266879852612) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 139646433083408) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 109959216480328) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 8560117987306438590472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (node (lf 499739) (lf 112162266251316) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 1130493675819008012) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162455) (lf 9076626824669780443150) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10671546511) (lf 1135002774548742190) (lf 10671546511) (lf 10671546511)) (node (lf 12953559225) (lf 711654511084814364) (lf 12953559225) (lf 12953559225)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8781587028970692018232) (lf 3162371) (lf 3162371))) (node (node (lf 10920940896786177097736) (lf 900805692213133328) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729796874249) (lf 9372080991117006307372) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab47888047053200ac099809102ea0c9a889c2c1221d444684f807ea21f07dc79a50fda1fa4422886c8150d22215444351099e8607dc79a910922170784795400580b60e2427c80050785442602d8389035218a483481d31e360aac1608f5321b613fc002c80d1026227c442879d0f7601fc002813ea20f08dc34851058582074a881c38700660e7a87bc38f21ed1c761c38033073e423c267871d1ea20a647885101841a0c9a87fcf41080e0f4a84fd09f10051c76019839f211e131c7a885ff0e3943f6313839108220f4a87bc04f21ed43ee3149068a1f300b401980311e223d04271838f0c0243de20e83b2a1eb0e2430f84f7078543ce2da8544a1e3405c40750ef90aa1f72876c81521da18ea283c5090a0e15aa876c85510e943ae8448870a1d30b0c7a9508f870e17dc266839e8a3f0e44204908e8a3b14742ac851ea06701dc81950e78972146a872c6b90c16179a871c4cf073d43761c3806107be13fc86d90dd027d438630584e121211f661c787d8a1bf05b485950dda1a6204a86dc61f09fe0f0a16cc63100d60f5216bc2d706260b6286cc03f2181435e2ff86408fb71f6c3d5c8910f55435600a801102a10f3e1c883cea1a722143dd50d18852022a154c07107a50a96154830b0549433e0ad873d0b0a0d843af8fd302f5405603b901485d30ba437950cd8c2a17b435a863b10e2227c4478702a197069c02481b88de72c241778afa8ddb1bcc2e886ec98d31b3c3688c68a193023c05e50c78d721baa862c6b90c161baa7dbc36b05a13ece7d990c51f6e3ec2862cfb31ef93ede3978fb69f6743147d9872d1ef54316398872b1f01430e09482a2a183023c06050bf8e821cfc3be471d8d721bba38cc7190bb21c720eac63303a942f61b2902ea177037c103808f045d42e645e87f3860e1ffc3f947eb91361faa85bc6fb0dee2c8285ac7170e2a0b3c28c50b3811e02fa858c16302ba02fa857c4bb0d8942b6407888b9142222a855c08f01b942a60d582070055429e00f85e6a14b18841e0c3890781428e1c480630785428613683269507013c0964a45835218bc2f34a41950629143668a4095071b3c3688a82a13f22843cf509da112209a84dc80d113e1e72830c01d20c142661ff83e519b9425e1028244a12b04643668d56a12713544548835913620d2848c38f083e423e02283b2a11b179c3a186bf0ad522963a58791914a1e4442c85a2913322a439a87938f262262845c38707390ef61c483bca113227c40650878aae15a4238474d8e761d32842c06701051aee3a186baa1070e1c2f783f107391aee35d856a818f041409640c38186004c06350818ae20e8c238507f82b60d74069817ca0fb1b8436d85e6a0f71cf437b875ca0f30ce432e8750a0ef217c43087fa82d305642d184d102d104be0978015026941d60d380430c1a0a5c0df408b811600440444785801e1e143c150738c9a110a1ebc07507ad41c62d2876120df22c442b50058016000480243d78722145431883d6a0db0dcc3b3506b8c020eb2834c1a9057e074a833c62903a541960bf906382a6418601180dca0bf09d4193505d8ae211d2206c391081a189c1ea505b84da0b4a7dcc04f026121164228f7b1efa1c947c14845908a3ec43948fb8908b1cc43938fb48f131e2442285368ecf1d043b343d187220f4282cc38f034e0144015488d897215aa43fc89f10fd1e363c6888c9a83350c6a0856aa0af183c02883b0a0ab2154404505382fe0382828c6b90e350f46286840b07a1413e206904d8c4e410a825c4cf1671412608383269173013414e81308f6b05fc45c478f8f1e1ed204cc1630131401629b9005073d411e4428844a08b0e441e8504387220f4a820c62d207318d41235033872240e23e5d0330f9540fe342824aa07b12243ca87ce8f371e6c3e5474b8e761d2a45cc0dd00460542412c8b9104940ee3a081d50c5e18cc3b350398c6a0f4a81bc63303a540d60d481d4a06722cc42b5031824e0484015502f840a092a816c57109d540ae318902987220f5a813c3910c6a0f5a812c1a90c6a0752811c56f095211c2810c2050cf208b2637c7690ee231ba80fc4b909e1407640287a791221e9a410c8b310411ece44287b290f7224443d501b8d721ba280cc56f08e1405e4508802a02b18d40e9483990ae22cc41c50138f8621623cac79510491e6e3cd88570b4940467ec8858907f218441f500f8f2620f2806cac520172ccc0c58aa8a01315dc23b5007867e3fca802c8031142210a801c15f02c603723a7c6cf066a1d3a800c205048d3ffe2e687169ffb1e5c4564ffb813619547f94ff99162228a7f5c3331fd53fde16d831b049d3fd60d581ad064d3fce102822c9fe310fc2b54fef8e7e0d2434087549fdb1cec3a74feb8e761b3c3a74fe98ffa0de27f3c7f90f87229c3e147e78ff2229c3f34fe587260e542b54fe388b615aa7f0c1110d8e13b27efc26d1fbb08141a0832690cb05640b447fd9fb21fe23ecc60b0765038e44f87d881c3038400d80e28f331e643fe47818f0221942e548b9911222e27edc4b909d93f6645388a49faf1fdc7eac8b30f953f4e45d87d190c21f42458c8b311613f4604d822c9f9f0d041144fcd916222cc3fb47c78b06161c5e147978f2e1f1a7e5c5830b493f260ad858706aa05ea7e3c43d08dd3f1632983210ad5) (ReplayFast.packedGroup 6 0x189c1c8800507b2200c1e98e609007078440148478fbe172c3fa886e90073d2c2778627072200141ec88031e55210e34885cb1102228443348178ae213b21e9c06b07a5200e03b83d28fd3161483845c58a5a2d8a277c5c500aa3d0c1c48f4b09de3984033806900ca3c6c7958ee70342188440186230c4a3d3c7a9823d090e13fc15b87e8900713bc7308f4b000a3d0c88f8f4107ba43447a447838c861a42277cf4b0f0613bc7a147ed914221e23f4c1c322420f123f0c5f709a61b622e2cf43000a0f642e28f4907d60f7473087dd9e82011404347a9913e1ea23dbc891110517167a590d10b891ec610c85f308a244422e2ce611e9617143c1c6292215171673084ef9e9600141ec83e102ea3d02166c041010d0a1e3008286855f004c87f428789c643da080c5b50a8d016645987ed060d001602c800500d6398403b910a800b01647a58f43020200140348f2b00ca3b9c11a805500ce3c6c31081a10712004400d90d11e9213e41e1880f102a228442a88030f621f740e182ab056e0bdc7a9827b0c4a447c7a082871e220a647a8908f099a17dc01b83991d5a111486f428781f6133c01d811c84830aac1c182f882a30b348488f40800b3d2c0028058823702ec09640898d721c52002ce61221639840398f1b02a23d240378ee7020218a47a18055003e03ac27c8d831b02046c04480031e22001417b82f9039e0a1c149836504660c9c1208f4f090e1eac068400585560b040028f5282a3040487c806f1dce01cc78d86291e86015400f80eb02370e246c18d8100fe1e843fa881721b603447a98f4f05820bdc17c81cf067a0d941208327050e09c4788871b09ea022601880fb011201fa080c10100d244ba080d10f1cc1034630e8487078102263ce889f0f6e1e843fa88170f3e22843c18389078604f41df85c501a2003a02ccf4b00b239843ed811b00b239847a58f43055e020404490fb02a1022602c8e611e96046c157808908423d048688100855f3d0c79a82af1e3602240408429084201047a48f411e2213bc0a8cf2b0c42018c0d08013002a00fc75680e91dce05fc06d815120c608cc15590ef10290abe1c48061011202041578429084201047a48f411e2213e43f044ef871206a431481d305560b3c7a9861f09ee1ca413242af85560abc27747e1a226050208dc0591cc23d2c08d87db8722189c20a83d28f7f06a480a44f38fb60352277cf2b0352419a141c4ef0aa213ca132c4cf007614dc4218847114221544018895073e16f438241ff81f6133c09f85370f7e1fd4424411b9e96016473082651e86022421484211e923d040808081002a010401f8f111d5a133c4f6811b13de12e4275857113d2114487e411b89ea13dc874815482033d2402c8e611e860e2478d806109f204040d086210786203c45088030f061ec4040802d008200fc7888ead01f6133c007811b013e0e6a080cf431e923c6c27c80611e96016416e83891e5606a431481d305560b047a9851d21b62dac40981ff0e4222143f08f510f76222409f87e9020203ec1418f1105322c121d9c38f0765099613285e9224e108488b513187821eae06a87ab1021449e79a86410c5244c2132cf351e8644ac8938f1b04ca44cc89850efa1de070a899c4291e9206a431481d3059e3d4c39489f284cb0994898c1df1e5509961328eaca24f449c897cf2b03be3cd2893cf4300c244ac7568f35071206a4314912703a63d04155826508523d2427c8141225b3c447a6c041010120262f3820d0d26092a3f1c451073b08645684265a24e3d0401b86290352074411983890c8217f47a68451073a202442a87e3043209941778a6ca25700fc0405129861a0912893c629223f10840ba41418076133c07d839f027e200403dc89f0f6d01667a58059028201ec88a9116a23b0e3c025911c859b138c27282cd1e8105067a1805b03ee078407580ef1e6a3cac7738ead035218a483481d31e360b040a08f5280f701ec0778eaca223190c331407b80f6442a86fc16d017d0dfe07d813e80f718a40d481d3055607441b5807b1b0636040fb826301d63cd4773906905820aec047823f1e363d4c193837f02823d0c1c8911f1e92437c27d8801113e1edc09f80f901f64444015511f88222c8a0a0c6290352074c155911f09fe204c44287bb028205e4855512582da064a87fc17f01b9437e31383911e92437c87f51238bb61774015506387120f0c27a9062a24343bc40a511f8712436c78d817f2155447623583b0a23711a422f856aa223011c78850df80660e1c0778ead073a0e7c22284cf1e22011c07590df1dcd44260b68047017d01667a58059221617a40d4862903a6190415591091ea607dc79a90691e36444488bcf41222717cc87e5111883a101c7a480051e8544263149112a1fb1aac7a642cd8bee3d42163c2c7059a0c9a02cc0591e95001630f800480b31aac02c488f9142219c2e5478d8352074a38ec78d101104ce44f888e80b3442c88490fd00b23d4c88a8f411e92189c1c88f4d0352074c0e881f705560dac79a906905763c6c27d813280b344547a080331e92445c795805903ca3cd4888871ca2331e7c03f51178c4e444e0d4911303a54456313840702eb1804320413380ae360c6c08387006601fc3cf879d1142227c40187b7211e0e741cf813f1ea2114426384cf01f2)) (q (ReplayFast.packedGroup 6 0x13e44f74f538a5227ba7a8c16d025d3d2e091810e914300dc4504f498bee0e7a279c621046a13ca7a3c30905b53d0e0228f418c020eb279ac26f021d3cae31280889113222479c81e31e513c6e87883c29e2315c4774c4eb0ac211c2773c82b10091f4e3e9854c9dcb02343c247d989ce1f62771c06b20893ab62cd81889cc310fc04c4c6f9afa35fc2b54b3b86d63fda2dcd08b0b720f02459c5291675229e30b83c087ab18b41ea48a1889a420a44fc3ad09e1224e4488ee508fe3d1a448c47d08f63ba2444c1f903be3cba3d9c62f03a113ce27981c2801f1ecc00748859fca3ab2437c633216921b6032904290d71c7c86647b580da1ed2434c1a9207521863a28fc482830e3c0a0485f871e439242ac38921b50ba61bb82e890a71cec83c48518b1241ea3ffc76f18dd05f60ad817c8363067c0d8416b82b205aa0b3c15902cd0e661c3839887370e1c1cd43a1870e0e820bdc15b02f5070e0d081c287870e241e1475f8e7a1d7a3aec73d0eb91d3e39d874e877f0e241df43c587120f123a8c73b0ea11d8639e87608b7b0fd42de47d38ffe1f4a3e4c7ff0f911ebe3ff87ae9033218440c481f90c2217a3fac861103d1e863fa87a08f0f21543c3478b90aa1e2a40ac85510291ef642a87bc903b222440e47ad91121eb23f7c8a70fdd0c1e45383069037229c40d482d916620b2135c88504d5213e44288929057224441547a591421e923f2c89f0fc910ee44f843a8eff227c3bf45cb90de172a426c86d0b95212e43585ca906321a42e5454d90a61532417c84f0a9920b6425854c903321442a647ef909a153225bc831096d1f9641684b68f0f20bc25b443b903210ea183c7ef060d09ae3f2826a801f1e1c007477f8efe003a3c5c78b001d360e31683ce81a3017c0684d8180ce44aa154c39105512c163a190ae9083018c852480d872641ca3ddc58f20fd0f4603a83d08eab0e3c835410f82c2043a362c7430d89083e0d5820e83a306a40e841cf8352073a221c393088505de0ae8176837f069c0df41bb834e06ea0dec1a7037907360d481cc875f0e3c1d743b5871e0ed2329c7450ca50f561c883d484f306b413c44c5872a13120dcc1a7037106260af81888a131cfc3aa43b186763fb21d6c38f07610af61c783ac857701cc81b42af80e643ea149c077204909961c79056846315dc7f7422b80be018c771414188ca0ec207cc31b062a0b4a002c1411e8603e4582800500ce017c77382af010107fe25c851682831424795800510f20a4a002c005052504d6115830d0461001658287bb00d200147a48141026a03e20a0cb05000a3d243dd80691e3601847a181358c6a104c8214005800a3c6c0a0805d1dce1eec58281a900d201847a1863503a2360c6c0901505760af411f83270556002c0b78f5309f61c9482183d9081207fc7a08f110bde401402084c7026907fe00287250c2a2c141ec840904ca3d020a0c7bb160a06a403480f9202a0aac0b78f531e3613ec002872502820f642048f4103fe44b23f8c409208504062a68307020221423efc3f51e950b663189042828303e416c8b0500d6001416680871e2201147a083870bde0fd40a042d987222c1427a84fb05b23d4a2dec03b1e9514de316904286ff1b943be42998102011421542898c0e44720e9c36b1fbd040643087f081f32c14002810101f23d2439887251e6a3d4c3dd816f80d2200a07cc0f90f7505463fa87de81f32c141bf810100823d0c002806902a23c6c0b78f3510060b347a9841f0e3e3d047a884e505320bdc09882ab01f243720a8c101000a0a2479a87271ea618cc28782cf1cc104062848b051e5601a40028f4302023d241f486170526200c7a984f721ea20544068855113e21d444a88410a6e131c31d8b0500d2200c7a980050b7a17a42f687051ea20aac0e9410186fe3d0c0a883d9000a0f7c7a084e3020141c621f847482a31eec0a88b05000a185c1c4806902de3cd440190df1ea63c6c87690da82a32c1400285e90bde0542833c0811e9f004c06f47dd808a107c842437f86fe1eee795850983c600121bfc2931e2200147a18b0500d2200c7a985091e920fa427b872521ea2034409889f110a21043dd8537098e13442678f511e82182c0e982ab057e0dfc78d41d3960a01a40d481d30bb21ba43bb82f88a132c140348f43000a14241ec83df0fb91426582829300d2200c7a98f11000a3d0c838871f1ea243847a082891e3603ec12090dc85130014582806910063d4c38f8f5103523d0c6c18d81057e07340e982f705f218bc19e828906ca3d3c1939067047e1424773906d090e2d7437c8b14a0e32c1403488031ea6001430b838921be3c6c83890daa1bf2c1403480050c2e0e2415f906709ea0f0c838c81510aa21d48388f5121a317b431d5071960a001430b90e11e8217bc31d5067960a41960aa80150101418e0348086a06f06a41679036a04f019c83242939e6a05be0fc8004826b0a4c0b78134900706a44014833914e20ca7a5c3870bde438a44dc38911353ab635d856b021a13121cfc387073d075603981a9059e0752730c0050e5a1c6c35c8f50960b39840fd800490f306a443c489b89f20f0a441c1a90582405241ec5010a9a20f444d884e90f30afc80a4867812615aa424c0712051200e319910489df0e8c2a143d380ee409a002cf4b09de) (ReplayFast.packedGroup 6 0x40a288ec35b223946868c690130b45467e24b8583233b46348cdd0130b494666066849702fa1f2c2d347af8f5e218a8cbc63d078e10aa8cac0b702ed464e2b0855b0a3546460be918f8f96168a8c6c337014205aa8c5cf9b1d320f847d3518987b60fcc73c47df8fbe15aa126c0710a41092612683150491461e8a68852a30b19dc2374c878d9e1b4464351838c66073a8c0c4c1021d45fe03781cca2fb0d842c88760a2a304448a850b98e7a1be413490b90ebd45ee35f84c4820f1b0408348998dee22641d8503f819240fa8bcc8b1223d45de297859ea23b161488e51758cba1d3222bc43908ad45ce0e28fb68f171e2c42651718cea19a42f3515b8b12456a8b7c3570ebd45b619a86d51fd945ae1028373049545a613682a2a2cf156c23a51658c0e0eca8b1c591223d458627682b98ac211d20e0c1c10571457e30583aca2bb22c43b048378f9220da8adc6f70ebd456611391578c1206fa8aac33b0caa1d428a9c4b90a31454636382a2a29f01bc015514d915a207c2cf514b8a52169a8a4c3610ebe3f4c0be51478c561c528a2c58d087244f28a1c68f0ec1450645a913f9fb21d3a89ec761104a122a89dc31b045144e63668feca26f163488f51358d9a0ec2899cff91fd944be41a84d4a25b0d9412544dd89ba15aa893c7010ebd447e1ad911d8df21d7a88bc455103a1f1241fc83f11751fd63fa88aca22718340dd510f888615aa885c1370dea0b52882c603037543f603a9044a1f71eb43e750f793d6277c06989daa137180c259c043037904062598100820f041c13c489b80de226a834c0710a6d3d262698f48a09f183c20b81408f6701bc3d94fc1809206f2793c60f1e4d38fe0268e3e9f7f00440df4fbd8d7a09e27ddc60f00a243327d7c1d103a61e327d1c07320d13e36026860d053a06fa406c60f00a20ed23efc0931019090612087df0d4a3efa7b3c5df0b9e1bba7acc105052a04c2793c051076515062d985409e33180420c81409e1f014486e47d9809e1f620a0c04b02813b560b690c89d3b04fc27a90289c7f180c3eec295037d1e7e03a904c8bf717ec84545bd887a194a211c26d05a9103603690aa84833f041208e9d0b7a1f7c7df8e3f081a3b5402487dc881b1f7c7df802d0022090474e81e103ee07b40778f671f1a3d6431482af00a20134301878d1e4e3e8c78c82ab00ae03ec03f879f0f3a405c03d813f09ea3c3c7dd840d1f5e13e47de84230c813c3e1208e9d01e23c3c7d750378c4e10443204f0fa09e41347dd8411089a40dc7de4e3f9c7e3d6430183d904823a740f08f670c52190271fc24103da3a7271ec07321b91f7e12081fb1d3913ce31a81d081e3187402d802f08f603c427983c08b7b090474e85bd0fbb07b47ac45bd84823a742de81e11ecd16f67e082411d3a38fc71e81fb1f7e437403b806f1f5e3c3c24380eb13d513ce84d807e848316f4045824108523efc0f18f67057f01a489542418b7a09047dd84250115090676a80f30b7a43dc7c682bf008a107c043805500d601a40328faf1ece3c3c23e808d048213ca15fced501e60afc7938fa3006e113404585bd07b2104c2148faf1f7e01840f185b91ece11ec23e80691f821ecc78742bf9daa43dc7c685bd00ce1f747d187df07b2104c21284291f5e3eec7df80f3089a2284402882b03c612947b3847b08fa0afc7e0889b1e1d1f7e84280430fbe3d6287bd0f703be3d9a87cc60d037d43de87b81eb1eb143de71f8e3d21ca07e47df50f18b9a410a877c043010d43b62e681bca1d30d047f950e5808601a486e50df8c0606f22ded0df0b79438e267839ea1bf1f7c7ac90d1808640523efc1ef03ae07ac7df8f67055e3e322dec5bd1f5e01ac3ef912b1da9423e24789ea8b7b423c7de83b70a3a022c86f8fbf0b7a078c7b345bd87b23c9c27c8f0f00ba437c7df86170786203c80b806921a23eec20d8fa30b7a3d3478c50d19e4e13e48688f0ea1bf3c9c27c8f0f084e3eec868c47d01da29e2847c7df1daa3f1601f8fc380ca020278dc4f907c60f0a3efc7df011529ce02181348fbf3f1478780650fbe3ebc20a840f1f7e1acc0f187b31ecd1f7e7de8f271f8a3c3c03287df07b20edc03084f90a3a29cc7df86171e3643ac1e14a73813610842138fa31f7611cc2268a729e3707e40f78f8d1eb241d47e1872b21a11f7e1ec80f31f76103c84784271e9a3ebc7d18fbf1e32018427c80370c2e3c6c3ef50dd8c52180c866c78d03a206fc0e981bc9f8b022c0748f271f7a43347d7851d1f89436e30781bea19b026c204840f1f463eec239844d13d1423e022841b010941ce30781bc8fb701ac3ed4789900e13e43c48812a0a301ac826447980860202239c4730aa611e281bc03b206d40d633d86b29137090c31790348f67090c3d9484f86da0b52403c06111350b3e31982cf20a1192e35a908f0e0a213c403421f843e192c83950b5806e11342dc47ab8b461fbc42c45b9894a20a44139017211216e2068c05f01a208e43d550af80d20202852c26d053d420e31981d0a0ff08342f3507b90e618ea83cd0ed0781193e32790738122083a835cee7114140762f9808d006e0864056901d21153d560f18f54a0af131c01d839ea077112c8415037899e0e6a812c36f064d40560338080a00b17ac8764ff78bd618ea7f7c62d20513f7e41687c09f8b))) (q (q (ReplayFast.packedGroup 6 0x18a40e891c50bce194c3d98808822701440228e371b1502ae49b830f064208b43f189590156155c022856908ee415410c8963008a08645ed896503de4722055c30f064208b449b87e312b241541d080ab08a217d45ed40ab92b21f8c49b830f064208b482a80ab02ae14dc66d8ce3043200b41cb8bdb19ae013c66181130fae1e9c1ce9003197d0e7604680e901590e5e2b48557072e0f7423b8be882af24dc3f18959061e0c841169055074215a42ab8157072e114423b839c82af2f6c66b841902ad0e7649b87e312b20c3c190822d073a41521d0c219061e0c8411685690aae0e82055c30f064208b449b87e312b2415410c85690aae473405583a188ea36cc66f415783de339a055c959061e0c8411689370fc6473465b852320aa0864016856902ae155c0af848d01560e5c1c385f308a211dc4af8b970b66400c5f98cbf0b0e168404680e9203a215c05683d90f461e9c29b880519b60e84663877f096a20b43228483087502ae1878321045a24dc3f18959239a415410c802d17b6335c0d7819f009e105c6618113082e14dc66d8389198e400c65f808d01d202aa663c16300be018465f90ff198d17d60f786a719cd044e2fa81af043206c48e981ef04fe18bc67390d719e502ae661830f063a1f543eb877f0f4e02ac08a811315aa2b2427082a6a39b41542b48557008a11dc8e691cb82ba057c8e551cd808a08644b251cb8b66065282ac5690aae32ec022804308ee470c67e81ef23b634524b2c96515a125664ac87e320aa07ec68a86231a2a24dc00b8019061e0c84116831703c207b40fb8d0119fa472c0e886030bbe202282ac16302be039412181e11a0125663f18937061e0c8411691d923ba256482a81fb1a72473412191e183c236aa82ac1fb20aa378402891df83da361a82ac0ef07c240724acc95903f637e24acc0ef0ad2155c316904307b2100c23b89592006086482a8d2e92b303bc80e8958a3bb15a42ab847523b203bc10c830f064208b4512844f03f6382a8edcad10d4e25928ecc6a50fc54076228901ca38b0c742b288032389472e18e856519fa345468286030c52200c8e5505588a2289243ec87d20aa422a8e5c5e7238b06ec3624d1da006092a3f1c16302be0c8418b87e317df03741254bdb97b601440228cca97b7335c0218d788fc71f8c5ed8bef1a3937a62c391909b67113c5684d1d9996474c0fd81d10c52361a5f7cbdb0fc6474c0f681ef03a218a46734bdb8fc62f6c67e81ef03ae34545fc8d0097b7155c2b48937008a11dc1878321045a1f8c68e91c3008a36cc6bc845117b608dc5f78d709b6701140f781d715a211446f08bf91b3534766c781ef03ae36ca4b1c45115a11f8e1878321045a15a40b0855702c6416423b89631bd21f8c68e4db39b6638b45fcc62903a1258e2ab856902c6058482c8477126e010c1878321045a258c65d81e11a02074431481fb1a29258e0b1815f0432258c2288bdb17de03946a04bef97b6157c18b81d10c661d9c5fc868f17dd258e66b81e11b360744314895983f6378249bc30f064208b48e38937061e0c841168161062e058c8e591c312c6256412381a900560e3c8ed896523b247143588d14a3b305748ec8928a3b7470c0ae89291a32476605188c89c6f07b46754959a38605840b1895923b238dc11b8daf035200ac2ed81d0a3b325640b1815f01ca05840b18d41035200ac1c791d8a387476c8e18d18a39724dc1878321045a15a40b083170aae058c23b838f005606a412391cd1a8225648ed91cb1a31476e10a82191b1535066a08239046a36ca6a0c5690abe155c2b28d29046e35028e6c16302be03928e5cd0119f233f411a821712b1471e0b08163238d24de8e5830f064208b40b08163126e085c10c8cfd238f06f40d385d3005524de1878321045a471c8e591cd0aae15a423b9003126d475e1aa837892c705840b1896112c600aa4b2c965089e112c68449659a2211446ea49378642058418b816302be09144ac91d90056259449b91d712c147660af896712c624e48ebc0d31a5e114467c51cd861e0c8411691c702c2058c82c91cd23ab474421091d3a3a6075c0f68ccea3a735c40f08ccaa3a347440f781e31ae147466c381d71b5547360b18161071e00ac2ea85690aae0eb43548474a3970c3c190822d238e05840b18daf239600ac0d391cca3970c3c190822d238e36bc8e591cd83ae362a8e5c5d30379471e2b481610aae058c0d4802b071e174c23b91c71a32472c0de8d8aa3970e3c6f2821512c6113470781ef0d4e38a28e3c5570ad20e3c23b91c7042e258c8e591cd239f07bc68a51cd8aae15a41c78477042e258c8e58d0908961a9c68851cb871e114422786a91ba947263538de0a38f174c1c791c70432258c22881bd1af147161878321045a05840b191c5035200ac0f785d3238f06f467e51c583c634024acc16102c625644ab802aa387085c67e4fbb8c6a01dc7dd41bb852e06ea8e0c0a902d546fe296852f14d946f633386730bcd46ee7f48750a3731d14326856aa36f05140a5802aa36b12ac33b8577097214ec1d1919709d23f1c83e51b38b0a1cf40ac87eea363147429084b90a8d46be25c853b09d546b6105824aa3570e3c1c9846e8ccb19c433285e6a3531b7437185e6a34f161488e906f0b4546962ec85cd0ddd468e21a842d0c4e) (ReplayFast.packedGroup 6 0xf6c703455f8cf602fa2abc021214d13ce4f0811913b1120e0d38049005510ee2f7908a8737118c132430f80920c3a18bc31719ce333c0f38cd2863b0e6c18e8ce6872f1c743f04317862e0e5a1cdc39b1b56076c6c3439b83d207d46b843979b8607a46cb431d999e0774665431783fa07946d5430f8c1208940de427f89a6307a115c16102c606a403b802a833316440be41579dce422a08ac0652005044e19d875081cb1eec06dcfd706f102b603b84f28157200c28d409d82ba057c0cc400f801e047203dc15d02be06543bd8192805f1e8c3eb8113005e01ec0d4816102c6027470580ab072200ac02181ef000902ae089809d1c16384c017807b035209fc6ea8d1102c6057c6f883df01a2037469a409d805e01ec190831702c6057c04e804302ae039204ec02f00f6044c04e85690aae06a413f847106420c3c1138115087637840f78d78813b0844055809d01b502ae02191c6813b06a413f80ad013a0fc468a82151b0d02760d4855f0aca02740558635022a08546c381f91aea21e440190292086104c28d409d84fe02b404e8115a39e33f204ec0f3042a11346c38d8f20d60272089c07b06420c5c0b1815f0c5203965f781d081b7344410a8004815b03946844009889a002203dd00300f502ae2b4855f0aae1594686821518dd01ee05680ab0226036c18b8321048a01ec18780ad044e00bc0ae81150bba255c4958215015235f44b987f1210d045603d80ad005e09fc11583d923a215a42af85570aca413408a427f82c2058c1c78045005508ae06d832100f60c3c0568227005e15a42af85570aca11c48e8822b082a045608a8d9e845747442b4855f0aae15948268483022b075c63740db815a036a03dc0ad00f6036e68081d719f901ee18b8321200609142b480db061e02b4113807b005e02ac2ab8115063a11c413f822b042a10ea115c0f31ae208ac693862108fa023411a9130863b0c5c1908245022a05840b1804500560c743508d40863b47544b8411582c2058c1ed827f008a00ac08a869f1a82255c4bb8215112109fe6bc8d2f1b36085423e823517b90456187831d07b20f941f191651b0e386c27084e3042a38c46a882a704fe256a06dd00301b5039610a8d7881b70c8405680ab0ad2155c1c7847100f60c5c12280db01ca044e6a0869f23a102b603d802f015615a41908161062e155c0b181a720b2010c238802b015a400c12280db01e603946a0869f022636ac6948d9b07ca11f402f90b4822708d40f18d3881cb25d44bc844d08fa34ba06dcd0119f211f411a8978815b0e446868dd101e61134469407b9a2201ec07490031a6901ee8018da31a2200bc1908161061e0c5c0b182451a6a08d446688cb0056010c1138005042a2872004c3db006e129485a882900121e94056402f80f60e5c06d8113005d027623d84a4805f15a40b0815d0aae058c68a8ce71c1637e401787e307ce0e2402d80e50c8a08546c381a720b211c42178de1171626644cd809d005601346a89119202e1e1408a839a8c8b34546738e0b1bf21f8c072805b07ce00bc2b4816102ba155c0b181ed1b0e069c82c8471085e37845c58be9133600ac02681b31aa230fc08c807f213e0e6a072c16102c611344b28de080f70e5c0b081630226339c4b2839701b6044c7058ce70fc6058c0b0839101ca06a4015802d0c6a37841f981ed1b0e01346a886451aca015c15587be80af015c07d807f0f3a01ec74e464590f2288a089c6ab015503960898ccf01b6337c65d80e5015617f42b4832102c20c5c2ab856502c6077c8e98cd320b238fc81b847119ae330c2758ce3089a133c34f824719de08dc60d4113815603942fe80db0ad205842ab856502c607840fb91d31a02368c6cb90591c7e40dc2388d9b09d635246d3844d0225120e6d18d9b1ae2113410a8be881cb0e5c4b140db81b60e5c4af8ce710120c8418b848301ca092c0f084f31b55120e2af8565081607840fb86451b56370c31a88790905036e1cb895f10120c8418b8df91a3a036a511c1f71b85036e1cb895f19ce20247168d1502c6057c5118de107c2034406d8d38944705840b18965a0b2477a4b1d1e119cd257e35680aa92b318948d8493782ba057c0ca48098d4602aa322c1e103ee36ac4018dc2872f0e5c0b081630f46191482c880907f20ffc6ea480999be0fc466b464583f61912072c321062e058c0af80e520720aa21cbc1fb072d1f8e07a80ef1a211e8e35780aa872f02ac35787a319ae32ec0ae815f19be228422680f3100a07e44158cd3094e16741cb40d1811a03a424380d08faf1a8405547a382c2058c82c864583de332a2fac05b078512d63238a448907146c81443a18c0e105c23183ac872f0e0c0cb415782c2058c8914113899e2d1a055c937061e0c8411685690aae02ac68c811308ee37940ab8ceb0086470c6c58397074210ec707842703de38a221dc0f3089a28921d0c3a1200634f21d0cdfd01d20e8451183dd2396387a1d0cdfd1c1e0f6c23e8bea872f02ac1878321045a24dc0898de502ae33ac02191c30aae15a423b8d19072e400c69e80e90a6e103c512844d1c1d0e5e055893702ae33ac0218d8b06420c5c0eb81ef1b5e38a431481d1082a21b4125415781560c3c190822d126e005c00c815703f638a20abc1ed1b16180c2b48321062e07840fb8daf1b8e)) (q (ReplayFast.packedGroup 6 0x1bdc5ee43b58676219208ac263165a0df48e9838323ce04540d483b5038e32ec48a894a876b479c34d8195022a47b41a087bf157e1a4c2e686330c5e072431490bd01921ed406e90ab00263fcc68887710d5e19ec1da842f0a8e14745ba8bdd139e274662e86f718b51a4e0ae81a9040a1e346cf80210d25273e1ac81990fa222ec8b18b709297473c3a187450bcd25260b682268d37479c0af8341022a06a465d869b04da071c0e9906b0e8624542f3469ba3ce04540c58b730d362dd45518b1b16e22d5c19d835b0df2163483f88b50ebd1a6e0af82050e82226c0e98faf1ae201cc38e431787be3a3a08ac38323ce274410282452002045434d8021003e019435283170d251a6e34d9003139d1a6e10283410e82037480190ab004e089c0da869a822b08141229001237625244a586a50d26045418b51bb86c246ea8f2c06523c947de13682d093a3479c0af91f72001273e4e889cf0d2547de10283410d4208a40d389150d2547d625c84ea9a6b019c69a4da38676368a8ecc09b23b1421e19d90868e9b22bc3a6455f8abe089a8f9c18b154547c666a81f919d147be37482a0a3db01a48f251eb8c4a1d9a8f4c6f917b9479e12c8af0a3cb0d047a6912b010206cc14f831b044d332e2ba8ccaa3c718cc03781d0a3c3189438b51df898a15aa861c58b06c2256c09c90c2a3bb0d7c8ad51db85160c9a8ecc797168d47561a081b3024a0a7a833c06520cd474e1318b2ca3a300fc11351cf80f6074a8ddc205048a40040648685237606628e6c629048d472e0da87e0a393019c0328188a0cb019c83251c7838e091a8e2c0692105470e12582450c5e4706034878c8d2732ec3498695187e1d0c6d951bb9fa645f234dc3730d35435686a9014a3330dc47ee4cbb8cea32ea8c1c0b5044d45d61b886971136367a8b3c14d05a9459612d8af09a2315d46885161889e1d428a8c0110399453e8c18293039a01cc28e4da390ca0ec40888da2a29315c48b041d58b360dd40ea5143865e3fb289dc7110ecd44c61778b70a24f08141a286790a120a5c1144cbf82ba32fc1934cc38682330c14f469b8d361a646d951238cf604d288cc5610a31226e1b9869b048e18cc68a41d583aa226c68a510ba22a11ca87fc32d0f09438e34286f51a2933f62c69142917b33f445e50c39fa605ea85ac963221605ea853c5510ac211da84fc1ad1b8540fe8be903f0331421e3a88ffd168d41fe7ec87c3168e1d4404d865521d141ce2a79166a0d71d1410483269aa316446a8505580ca02126d5c0bb1b55412e1f68f7ca073026c82e503786ba05f280ecfd90ea13f5e0b0826f1fb93d2619d8edf10c9376e06c8dda9e871c4416a47f590a61fd422b4f1b824a465267cc0cb06ba33e2773c06f01bd3b7e7fe83b09d5b12ac81a4e9d89da38de3638fec9c631ad438f8396997f0d0410d8cbe9c5b0d0433a81b5045d1f7e0b980bb0fbd38a603981d09c3f1ba41514e13823e04940154e0f96e20b9458d4dfd8ae234726fcc3a308e537d63638df18686430a22bc65d08ad2e961a98355174937961a0831b0516089a434c129033907560ea886900de1c7244dc89b10d201cc0c4411b808e046a6c3c3a51a5d0c8618d830d0642361a6f0c31b061a0a826edc0d700550e5e1cb8a229ba30a84151804d0379371e23b841708e9370e137802a9b670d047ee8ff504e2179a6d7c5710746333c2744dab8af205da6d3c30f054d368e36382a69b3f091c6b8824a9b370d0c0ae826d0e11365e21e843f041d363e105824e8e130dcc3a0870f0e12361a6c5c04b0869361e7fa907f064d2ede1aa8351176d35f602490c89af3098456c4d7580de200a6b8c06f0f19359613883269aa3032c0be4d49864e3fd410485e69a83023c1164d3d80960ed269cc02302a91afe35f85e69a6b019438e4d2f886a10ac03590289a5301a40e64d278176067268ec3a308dd3466066858f02f90a1614283269a2b166c1ba87669a2304a40bb4d0d8d36179a22bc0a50922115a684c2090b7934061a88fe899fb1e641bc4cf98b1605f2679c347017608b2677c6990b7933ae1b6832699b708243294cd78272162c0bd4ccf8ac211ba665c341025202ec0bb4cc7808610d2661c31b045d1b2e365888e997f05b414f484f84da213a65dc341036a32de1028228987f1a4c34a85e68fd31cf43f44c1f87ee412a60dc32f23752fce2c1919897df184c7fb4bdd8b224522078c3e701e12f6e0308f1a972f00ec87148b38a6622ca3c3c38d0f0d1f961c687e4896f0e3425b426b834a09aa5c5c3372381258e2c8896292b70d6c4ad4b47867605aa2fdc03d0bf506ee30681ba944700ec7a4499b867245d2167c50f059d266630181be90ab018442a4783890e187411c878284570e44115497780a241ca4bac4211e8525c61b08fd5116216444b1817b0dea04dc28d4965824e05da4b1c3610ebd257e19d87c31fb221948a883b092b7162489349578b0a168a046c5810b4500d61848228801f023401a800e9257168c404d06f0ebd1f8e123824b011e453a3f0c34122760a823ebc32f22711e9633d822c8f4713dc76f479d8b3a066a3c2c0a302d51c761ba8eac88cf1174233856a8c8b181425a448382c2058c24145dd8a161c6221dd017087515a600890428acb15946fa8df107de37422b2c5651bb60f8c6ea456587ba) (ReplayFast.packedGroup 6 0x39aa966c94b1ce6077c73f52cb8686427c15182a1034e384a964d2c91ce2075c73152c983da078479652c78af211ba962c15d0efa42fc2bd856aa587126453a52bd8a6627ca1b7c26d06de0b427a5c26f1e9512ce30484b2960b1b7c582518f825602027a9c97709d60a7427444df9ea627ca26ec4df09b935261a08d48a04b1f0c5c54f2f9f4a3ec41f68e969a7b181c69e4a9f80820a9a148c06b21dd05ee2c3918f02f50a162978a9e83fb4af4294852f16bd07d6148828483e71d04136902483e305fc08741dd83e207f479781dd03ea07ca0fec1f103fa079c0f94f2f9cb607a479441f19e5e4b0c0ec81f103e54b0e7ae81db1cfd3cbe79c8f2f03ca3992960c60b0dd14afe17c8cc2a57b2dac2928b62a37f0c6c18682a6944316740ce4a1d943a28826e1c34302ba3fd46e1832694cf46fc540853314cd2f6607580ed1d2d28865108bd904be28ba50ec26314394aee2ec85cd0dd147be0d381ad23dd4ae6560852f15754ade18d9212a3df17942ea91eea56b1f5c1978fe8a567161c1aa92b18b4a1f2c0be40db81b605f2957c35d1bd1250e4a1893910a62542956c1770056154408752ab965214bc59752a995b614a456b51918b0e0d548c848b391662dac2938b3ea4270a8c35c8e1fa426387a953c81f0b4d287612b825d14394a8612d8261158d4a162c085009a73006c69c4a2184b2094451042c982be0b240c44ca786761f0c7ec8b470ea2026c9424c4d8c1a1baa623cc47194e3132623c6cf188d0b2616483269ddb3bb40f38f0685930b249505277802649da952c01300220372951c1bf003a174413c46bf9fca1afc2b552a182164a7e3608278a51f1634067928e9b570d1c6d5529d98b602024b2c575068e02d44b24d5186be354294dc59921cd49be1b5926e988f1b3462352999e9a010400e8130a52f0ddc0cd5295865e1d42931d27b0d72498a949c4bf0ad54236318908ca52319ec679528f8d1e122a100c0c904014a361a48326a517025422152898046007406f52878ae215ac22f84f0994f1b4465352858caa04d235ec6bd0dd51b0e36184c104f10a0613a82d284d309a414052838e8609dc193503f9faa22c481f52818b1a2d5a93fc329217149f69348ffd22d9122e21c8491091542e61ab8b3b85d60de23f5c7f71162456a0e0c6f90381080609b86f50d0a2cea0e0c35b05c209a40ad859112c62f7485c88b7019208043f581c1048949ee35c8716a2770dbc89d52798c4e179a93bc01101bd47f61b691fca4eb1ae48d2871684fb0cec13e5273845249c60248998a4df3f5445890b5063640fa936cfeb1ff2456a6fcc4ab1bf145e68bc8feaa4d718a46b8526986660464432526786a20de27fdc33b0f863f647fd503f86c240fa66bc35919ad49963678edea4c71734375526191461d3a7fdcb471ff61d4292fd14122c5497602890da84fb1f0c7ec886504fa0ec292dc015003a02023a6c33b0e9a2d1a92cc22d0452343602490f8996b07bc0f68e7e99630e541c784e898bf0124023829e93a332c44e88c5e9963343465a86fb1961343637c870119591a6634c8d0ca4af004409640c7818e48ba92ac2a3009a0a82929c16d242949460239214a49f006c00880c0a49b16441b0817a8ae70d1437285730a1106661b08198a4970eac095902ca49315c423b856109e1491e0228472a48b48bc021829e9c1f383c5964d8f8bb618ac6c7802aa487228c1d85241878e10ca91fc20b0162398291ec53b097248ee1d1902ca2e705248b95239836e0a9291bc1ab0352091a91ac1c522e601b41245233868634440949214a463092c123806f215548be14f9213037944063a29100a45b08fc7db469b897214ec2b883a309d10ad6458869b0e7a0d640ad8fd51162066415a80c900b20804125522b891a1aca914c149028600aa913d22100e60912912c3591a310ad61ad859112c60ad40bd4ed1a44a3b143968ed0a44b1c8c38f8ebca2f3228c2c691789acb1d0c6b25223808e01241524115822a097c56c522184960914317878c911b15c4446521fa25600fc00d80bca43b1b243c04d359a6a020a78dc57906863c6a90dcf4d225605da7ffc6b91ffe1ba27a1c375029a3d0a41fc83f0a014866260856aa42f1b946f85215a4263f0414f50b58b220d847ea88b12169484e14f860d054548461368df099d709b4675520f854218246e8520d867244e26cbcd97064d482e2bb86770a1148260a691f6a40f0ddc0ce520580964322901c599031148063fe83b0a2cf09b48b351ff8ae211ba8fec599029a06228fdc6310e2d47e631987169dbf3b7c8c6474d8f921d320f9ce6b1cb207cc73951ed8a9e13aa8f5c5630aaa13aa8e9c35f1faa35428e8c6790a11449e2cd8fe49f5f188c8f549499fce0de208ac9491f5e04540ce857b224e474a89ec63d0d6532fe2c6913c98b70194034824492933ebc08a873f18b624dc0ce857b197e252262dd1d31f5e316a65fc7530682474465f91e786360a3411451d1868204d414e8176929315ec39f83410a12479c18d91d112920a928e8c341051647428f3c341064e08741505131a2622cb28e9cfaf181f098c12c8c0ea3a308940bb5183868206cc8c151cf868206cc8e8507f9e9a010400e812c9f5f1ddc08a4c5d8036073262dc3710335273e19d8784929707dc0fd81e11eb91a6e342917c8d27)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba2158c3d921e20e84158826507a21ac4356c6ad07ce0f846eb46ad99c20f6c66c43d1a1e20f64158826507a20e8466e93411ba50ac61d083d905623c9c3d242d38ace155435642b18ace155415882d30d5b11c4187846e85a71ac41d042b185620e840268603037a43c41e883d906460c4414382d30736119411642d3a13233746f983fd1bed0ac61d083110aaa1cfc3a0831f0ac61ab49388c0b1e320ac427682a30b6a4b3a158c3a107b2180c32086230c4a18a487883d10aba0c6418f8563052e13841698517213238141588dbca133426467083e319c942661f383eb1c11302e1d087a58d5a0c3c2b385550d6211ba356c5670aaa1e944bb84710d5a11da3d2c32306221e921d0d09921e20f449978ce91bf60fac1f38c0b0742383284cc3d121e242649ad8cdd07d20f7c67283a119b14d6e1e890f121320fe41f684011ba60e846fb5099a13233841f68df2946711f40768a32a1e30f6404543a1874225da877c1df1b491a1e34390ef1bee0f6c70450ef87de0f746f946879ba6375c1f18dde87a30f641e882910d0d06e61918311037206fc304822c87a30f4493c81fb1bc6390693c81a70c1e1b2c9ae4c0d8e4e1c7c6dd93471bd93026721871f1c81211e3578de68d0f069c1e88cd90c1e172e3658cd124f2078c67443d187221d1419185670e860c942ae83190aaa1d0418f81a7070e0f442f783f90b961b2c84685e70c2218b4877805500ea01c403583cd19920b6c1278cc119a233dc67882b7047a06846048c07181a070c34386fd108d43be1e883f9034e172c36583d921de413e0f18cd08b970f441fa83f907b2054630686090b9a17bc1c382a921e2015403a807700d633246688ce519da33d46608619209e33c4321823d02a24d3c67b415183421ad415b85cb02a2070a1e8d27907a233a41ec8290a4f3069c301927887a30fdc1f983d91c1a38741e8935b0f7e4d760f08daca6b74d3c18c831f20660b6a97cca450d651b2e3a2874307224be232fc7ed0d96197a9acc657000e223a980cf2709c64c029abc7430e8218cc38a5355809a3d629a7c7430e824d3a9a9c7430e8247ea9a8c3df14454d3e318850b0e294d362f783f922054d2e701871f1c090e86028832306220e829a3c7430e7e4d1a9a4c07101bd4d1e14b8c4ca68b0e0c85f504f8e8a0c8c18c87410c5a41a4122869c8743413c1d0822ca68716dc704534187e61ac46f952798e8a1d0c1c89278a67f183c3a1873f09c21ba299ed3011e4d302e70e83ed19c90ac61918319048e1d046d08e01056208dc6058c090dee303299dc7250e62373a0a0c14104594ce66de80631b314cde6d280631be54cd6315869ca6671d143a181a7071e183c2f353318be213342258398a65f37ec6f183e119d1129e2f785ed1bd9055e22585f302ae129a996c06921dd4cae1ed844b0be60f04000908aa6370d5c98d5329867e3fea2fcc0cd092e4aca0d8c2e524cd00e601c85f90361343614b8d0ca64f10f423a50a38c42428a43ec451006e21f43d848bd917a45ba992c56d09d14c8e2b0855309d120262c28808a64315c4274531f80d2074292bc01d24ad3f6e2b685391fb54c762cf901107614c6e1978957125621644318fd90f324c668a1872306f14c5e1bb8a208cfb169c83b90b88cd719ac2de45098cfa1b84284531586c2456a59dc32916754c4e2c085290b454c460378bf89f7f0d7c4954cfd839e07342e68fbe99df0834677405786be33f2018c03100ad1f8e91b87e28c971c8432545b987b616e24a4c32d12914a0e0b09282a39717fc8e5530f86be24ea8aec58522ba168a96ec39103524b72986d2e11e5e4c2e74583f11d35171629985c48fb30a843ec829e97132e248d38b94a6130ce47f65307866e05aa982c30905a925264a4816aa5d318049744bcf8b0a161c2c08bcea607138c8ff530189c20a8a957c0cb255d4bfe2c2858714353ff67fe8852a5fb1f0c5a3809b068208b418d895e9fa3257c5a3831b1fa140de06590369c9703ac07480ed1c95391e07a80f31c8d4bee00d801101794be631a85e69d4713b427586e700960eb2729cb790a662d0a726ce4d1ca603bc7514d3d88d634f25eccbd925f203d472952f997b23c12971ce8b25c63a6a96bd2d71d36078c7384e4d81d203ac72652f78ac2154c2764809901216928aed15d10ad20e62d188390a054bd62c2916ea5e70c4c18482a08183008c00a80c0a5e3042409652ef83ae07b473752e5834e4b9296dc57b0a114b0e1ab87e8a10701bc84152bd863609b46cf4f4b802a09bc091922e9a230d0c6884b05a57a279a538c4bd1e9529b61388b048933291c96192db0931291e5368a71234e291a976c3f91f3133ae0af8ceaa5d719e42b951f1a3e207dc0fd8dc4a5d3012c1d952e78e2e1482970d2e11f3e0f847d452e5835608a2971c3df1d214b861f683f91f2929de3048682893329dc24c8a70a5bf488c86052ad8686384c84f92aca5bb18d48de5083a2fe420c2114ecb842e08547654c77893e127463b852f18f13e167c281f703f23a6a7c2ce7d03f63e1296dc499234e292259ac49d093e2cd296cc5ff0c060a82961d2c314d94b5e0f081fb1ec94b5630083b298d71be43808c6aa5a72d942928b6ca5a340447f651e78682479a967c3830ef94b361a291a90a1124ae2c2892a9297252c96681e303f2) (ReplayFast.packedGroup 6 0x187c0e882330b760ef427a86f726ae09022ddc9bf089600640df82b10e861cfc4078811202e1edc34885bb0de238ec7c686e920ae038a378c44b0e7e270c1588a230d9a038c88189b7231e33b230fc323063236c4123823712f1129e23d86290c060ac43a283230e860c640d3863d0b62112c3558db1048e08dc60a43bf894e378c1df86ab1bcd0efe0308dd7077e37ac23d83bf1bd61874158861f110e20541e0805500b61bc21dfc3bf094e378c30187430e8a188c3d98d9d0aae0784378c47919b1187e2538de30c06018416982b10e8a1d0c0d385b10c3e184431186291bd6367432191068c3f1d143a1873f0bce155c4e186570d4a37ac30e8691046608dc5fc8d9c8b6331d44d485b0877f129c6f180611bae0ac4698847d077e1bc440843bf80be1d0c3a083c1077e184430f84f50e2a37ba378c7b70f061a946f544a780c2375c15886170de234c4345881510ea0ac40fc81fb03c636ec66c8d9d20ea01a440184a71bde303431d46f18c2e0ac40fc81fb03c636ec66c8d9d0086019483a8803094e37bc606863b10e2422442a90151ab91a2e02f847d114d17d63a28743034e0c3c3048d170b6318f42f343a1a256346a071c44b089a35541878cfa80c3018429186b1076e0e8421885f51bc633a40718f8d23d6307c6a940e381c61ac42fa8de30742018429183b708620ac42aa856309d216c471940e38d6217d46f180610a460edc1d084310562155439f8563059e13a47198c870e5e13343908c411b8a38d414a80e31aa517d61d080610a460edc3a1855d0e82158c2fa872b0e4a0b3c67a8e4503d221bc6db45f5874217d42fbc1fb19b117d635880610a460e843a1873f23e217d43068f8d052e47ac37845f580c2148c2b1855509d21ac41d083b708620ac499785b1899a3212240c1fb19d90e860308523059e018429186b10aaa158c27483a11bc638cc24090d11acd12062668523076e15742b1813709f214645af43a180c2148c2b1855509d2010c1588617094e0e846f68481100e40546b644818562203c80b8b971aae17d434543a18742120403082b10c2e1cac0f18d9d099a1e22240c3a1090115060f181f91b31120686881e31ab10f0e0f18d9c874301a423c40618bee0e846e08061084a17dc35891f080c30e840308541091a0ac439c873f0e8216c41e18c89191a322c2f68617071216142cf885710b222c47ec875f0eba0bf4181835f0ea2190c5f7887110fe1a44240882d0d6e26843c043c380c20e842fb86b10e5a3d621d0c6b10bee1e9470e40618bee150435882b10e860c6439f8741063e01846f18e1d1b8a38cc71a860d1f1a354c374803b098e1abc71585f3073e200484483a11b5a07948518ce909ea302a1d0c73f0c1a1d0c37482b10e8a069c319888a80c301842f785eb108d01860308e25059f18341d040618bee1a2c7c6860d0c2e17dc2a082b10e861cfc0fc8dcf1b76352c01d86e9098e0e7c400908919520b3c9ab8d5b09ea01841e14ca98c2e0edc15883190e820c7c99c8d99078607a427a8cd518171c6460582d091174d5c2f3853b11fd1a2e0fc8dcc8bef222c2d8934481c7378c2fb8d4f1b5a018c31081a10712155439f87410ac604442698a2309e2200407190891992428c420862b09ea38bc38c82ab03861a3c3458ca9243a32aa6a7c7430e8218cc160871699931d0c3a087150e2e13d416090a31b59222e2a086b11c4e387478c816f03c636a22fac043052a496c09845418d620edc6b185410bea38746a784308beb15046b1861f0d620e241589347084a418c2fa8ce919ea17bc38f863b10e621c480b908926a221546628cc90fba4d54263888a8beb358c2a090630d6217d40fd87dd0c1217a414a8033056238ac83c8d6710aa203c80b91032116131c228812f02da345a83cc7dd0b9a3e8c9ae45f59ac615048319347095e187c35882b10aaa158c27881fb1c66354c5118801211217d427a8542a0c70ac49a386b11bc6129c30f8c0d0c7621c484488551aba109466c85f509ea12bc2aa8563213213c42a145419ac6187c35882b10aaa158c831934720f2378c60684a70c7621c484488551aba302c66c85f50a8213c484cc7dd0b9a3e8c0f48d9ca0f34d1c15890791816426487984c726aa4b3c997c1fb19e94b3e26385ef0c3e1c7c269863b10e2422466285f50a8313d42a050f3a13241e460593470c3e0e2415885550ac6222c3ee84f11671222e15885cd0c123e8c36b8cf503d236da36bc5ef0d6a1c7c31d8873202e222c9a6839f07321b5c9ac8ceca1331ac483c8c0b268e187c1c482b10aaa158c7198ce90bee1ad484c880121e62ce427887dd0b9a18247d18e2b1b5a06843c086430d5238ba879c4c709a64d546a950998bee0ac451191031aa6131c9aa50798aba1bd42b183b70a4243ca831c6b11c3a358c6a78f1983f633926b1c6b11ac638746e0c1f91b81358e6b186b10f4b37148f881df0f4a36b26b1cf190d6217bc30f82b11eb21c9c0f3863b10e2422442a8d6323e13d668f881e3084a4cb46cc4d639816358a78ccdbb0d6207e46f14d638f4a35626a7c0431bbe17bc30f82b10aaa158c83a84e91c4a1c7c31d887310e2405c844935110aa353c7ac8d629bef34fc6f3805f0bde41e2605c043084a42123eec04d0fb91e96021842520c50f4690e880087431d0c39f8f8d23d6)) (q (ReplayFast.packedGroup 6 0x36d20f4c3910e8a1d0c0d38de71bd6182431685e68377069c0dd8de70c121b2c1e141bb8562184c00485ef00be054431d8873202e228403581a707420c3c30486cb077905461c88009091a0b4c3a181a7059e054439587251c76391403f863122e105461c887450ace0c942ae8555034e388471286090e3e423471341338aaa158c8f58f8d09d1017e035804300bd0406003839100121234169874506461d0c18c81a71c56378c18786091a2e1b2c2f3844d1b5a18b47178247046e2ba2003c0070157010c0358080810b18d481480ab010a3702055c55d0ac621e405540858e56324a02fc413010d001e02f839100120ac43a28743034e33a46788cd90bd618b41c3844b0bce183467a808502023fdc4398871202e04cc81d93310732001c672865f0b8e413c31687bf00ee0aac81484f50a161c1467b410199d2186430a8cd119ee01dc40191f0810b1c7c3958cf7269e3392030c6552455017e32a868524560026001800900be018404281011bf5021693c8cdd084e1a9c0428e0080c3017c004800300c21ac46fd40d58c22188c31286291c0238146d086430d6a06843c040618012017c93c807923e2078406a8dac80bf018400481fb0006054402f86a919e105463548e00810b010c34282b10646157418c932d20aa02146d08d33049e019c11e8c15146206240668ba080c300240dd805f00c217da06ac55d0ac618d43df807710f20b0482190290816146a030c0090376184c06a85eb0caa0ac443e81e903f632f46868cf502a2405c439863b00c21c7c6a78cf682a30e1c30982b1144633143ee8151099a1b5c67b81e3110633420a8cce50816054213fc40b096107a631c91f08377000c06a82b10bd6374c43e8d0f03c607ec6d082bf19b9035600180d50d5e37fa06ac1a724f2035471586090d9636b40f0810180be33a206ac1a700c21b2c3049033081e1202030c1e303f6334402fc40f0521002600181a71be649e470680091c22182436581e31b4900260018df324f238341e880031be649e470680611c2e002402f82111bae17bc65c82b10e7203546d287bf00ee21e415582c11ac2386435a86150202385431d887102661c1427a84fb07aa382420981fb19c1040630a86b50bde0e1c3218bef10d621cc438875b0eb21fb480b888f0266444433081a3000e069438284470e9204041cf40d5800637cc93c81e31c1901860018df324f238340d3860d0d964d1c6d281e71b7d017e0018df324f238341698311063e069c02f8d1300fe38440308e170c1a3e340dd91130d9649146d281e919c101fe3a2873f14ed01860048dd708a201fa02fc0031be649e47068dd70562012486581bd04f6183470b800900c20a5402f8d4c80c3000c6f9927907a2383202fc5ef14460e5c80b85c120f5002638f872b1c324d3c704400380c20efc00180091c1a017c70b827f01a90f460fc8dbe84ff0ac4187860903f607e40f18ce11b7e3694021816f0fba06e470c85bb1a99035603080090d66000c03083bf0012383402f8e170bde185c15881fb03f2078c6708dbf1b4a05bc3178e191f461c7c6b0863b21d6215202fc1fb03f2338483a8dbe80131aac3018003077e01843a283230e860c642aa8563034e1a9470a80090bce18a46d28247046e07840ef8ce11b7e038c83a8e3f1a6e385c6a684f1090e09fa004c01921be000c0308e110d4a3854321861d077e17cc1c482b106460c442aa873f0ac608b40048dbf1c7e34346a684f11c2e134c51189cb117e0f444e4400980420c8c18c81f703be33846d280e304962fe2001c0090d4a0efc001844b089a017c715830f1a2d017e00486a100120efc00184a70c2e112c15884810bea07e40f1847d1b9236c46fb816f20ea090438f8e3a800700243508009077e0ac430f8e2b000634ec3d98dad03c2038c67440038be6017c23e80ed094a16e4414882700061fb480b90890f524cac06a85bf04a2198a30fc0090562129c2fa847d0d16204441580ed094917d630b82b11a7e00ec31781fb03f23304696816f20ea3e8c6a38d451a4a1c7c8028854894f1ecc0f181fb01c633421dec1e31a0501fe10c8bf4807734ec0f18d2a80130efc03082d305621d1439f81a7007601fc71c830f0c121a0c68f8211089a03cc004847d1a860ef467886ab1c5e185c2f788a103f2078c80b8dcb1b6a21cc83a816f181218ea1dec3b70e8615742b181fb03ee07847178dcb1b6a0abc3148d750a4235ac8b88e4309fe26aa03fc03b077e0ac42f9844b077a33c402d80332116202c3d080f500fd0ef61df844b0caa00ec03082d30d660ac43a28743034e180c2d8847d1a86038e03284788077018416983bf076e0ef423d82b10e8a1d0c2aa873f0ac6069c253830f0c121a0c10885f5007645c44cf89a9085e11340fc8d070fba41d427880e31a42134c4db403b877e11ec187806105a61d1439f86090d0608442fa82b10bb600ec22681f903f6078c6838cbd1a061f7483a80430c66038c69081bf1a4616ee13d8e3080770efc23d830f00c20b4c3a2873f0c121a0c10885f50bde0edc1588c75085e00ec84590170b7517d668b80f3001100ee304830f007600dc67d85f50fba07e468345bb88f61874158880f0782015423c44a780c20b4c1df86b3077b11ec30e82b10e8a1d0c3a081a70c06129c2f38557138e26a422586ab137e) (ReplayFast.packedGroup 6 0x158c2768f270c7a4cca019c009000e00c470480032666497402f8dbf052e385c39587210065017e3948731006738643128e0c8063000c307897706460c4401980030832106c92e8031052e47c2018c00312ee002402f860f0fba15542b184ed101a1194231803080bf000c02f8419083647c202fc0030622183c4bb832300670e6c0a0400980064974188831f0076002420b9300801300cc00380091c1900ce01d800324ba0c4418f841d050e4cf2004c0070066002470b4033a67e000a004c03b000e36fc001933324ba25dc188831f0d8e0a8c2718f27101a002470a862f03ce3692004c6390d0a3ab2003c00324ba0c4418f803301aa001c87084e300760a8a003c05f00064ccc00480070c661502071c3c70a2d001e003800300be0024999855d0ac6370499d85410c6a145c5b540d186763fa408940078012017c00193330202001c004805f0006183c0d380e2800f03c427a80d1000d038e07186cb0a810406317854081e3017c6e0800981aa00cc001860f0aaa158c83a800881a300cc00184091dc5001e27a805f0066001c15880f102020c3c0688e050e4a13ec6af90270d0a0c8c18c824b1a6608e461040d189ea13e427b8d6f1a4603448138d46820337fc27b824081e313d4019847b08fe381469984fb204e357a06ac05f0c72000c4bb860f071e1d143a18f27101a03545228eac81c7380472184f71c450356001880d1e4e017c31c89771d5a000c406860f00664244003897701aa19ec71040d58006183c019851f266618ac406805f000e18444bb82b101aa41d42a040d581aa19ec71d40d58bda1cac31d867b10e237fc6d882412112018c87a40618d6a43d485686d880bf00cc00380030c1e25dc2aa856300be108420f8e2b00c241d43ee84ed0cf62032030c0330006017c210841f1c3a03546fd93330c1e0e3c3a287430aba158c6e281df1b5a29143198e2f1c6a145c23d872909ee326a02fc08b0067000c019805f01c6390400193331bf618a403040e383f6017e00180330c1e069c2e58cdc80670edc24680032666183c1c787450e8600cc3148a4500be10cc0018977091a40d4132405f80064ccc019862923e200ee2da934480670ac40019333006600ec02f862326b9017e00381e11b6236d418780f11a0500ee191831919a233a4311824719e211ec11b863d182900ce0fd904e800f000c32a838f0c1e001c019803b19d212343a2874303c64be4668403b8066000c99980d5020218bc01d805f1bf500ee080800301c64ccc3178033026611f401d413380064ccc080862b0c5e035402880e3202a0c6419182450aba0c7c2b181890a420b6c0998151146603b411a8a1114f204e46ac41519a56349415b8d468267301c12c8a4a82031954019922a81ab000c20482908067000c00393330c220ac493c86230c5200cc042c421011501de23e847b1a8500ce66e8cf119a2190c23d8237221a2102003c655000e12340019333006649e401bc62d0d6500ce0019333056200cc31186290c7a00dc07a8a64806f00dc23d806183c2368201bc1e11b6900ce001848d26660ac4359862b03f615742b1851700f212342198e1d1bf638d407a84f714d100263ee84ec800f16d40018009000e13bc001925d06220c7c40684e109c64d14151403186460c4411640098b6a1514003c655091a000c999897700a20e3c2b3855d0aaa069c0038475016602ec0048f27260613847ed8031006e18ac01940378006001c4bb85670aaa1954246847501660024793803109c24c0c7ed80bb266600dc31286b2806f000c028838f0aba069c019c033236100c6001933324ba0f342868a7120b100260018977000e159c2aa8655091a11d4059933300a20e3c2ae8563034e1074202800900c218ac29091b70819002600180070a7a101420e89770ace155432a848d08ea02ec059933300a20e3c2ae8563034e0024018862b0a4200ce8db81948063157418c86370a1e06240ca400980064ccc307838f0e8a0c8c3a1855d0632158c5228633049614840399059028e0732003c2650a762032001c00300661efc15580770c6a49e40038079001212341588319063e00dc07a9033205210d4286850b0a76359c16a80311aa6013414a8f51037100ce003800324f207ec9ae4003800600cc6fd803783f6001a019c0070006374c019800905621aac6ff85f30896422c402887b006e084488886a51c0100de0018dd300121aac6ff844b000e00cc15885f32116200430183870e8a1d0c0d3910521be00642f3862901aa368470181e5052e36f2003c009091a0b4c00182b10e8a1d0c0d380070c0649e46e98cdd0d5637fc22586a51c0216c4071807e800f000c0038cdd000637ec01b805e80ff11fc6994037800637ec01b81f91b7900de00480031ba600dc6ff844b091a0b4c9a3816f1c06381438f8b4c806f000c6e985ef0012123416982b1061e01fc6878211006e11344508805202e1e9c439839d1a66017c3d98e010c2618ec0fc8dbd268e05bc9a5405f83c63682003c1a7000e040402f8ced0c121b2c827405f80d606ec11e83a1037607a402f823d1c42069c3a18745072238e431685e70c1a38ec2668151026617bc004848d05a61134450901710e6069c3a18745072218b42f3860d1c7601ac158863b0c3202146d8423d87221d143a181a70c121b2c2f3862d03c6))) (q (q (ReplayFast.packedGroup 6 0x132c4a3893d025213c2265c5830b4a218c3cc84af85de475a253c48f0b0627544a792b30b4a0324069885912fa3f64429916b12d112962248575091e160c20b85a510b23f6448e89230fae2432240d07706f111de8128858889b123c2d244498ed20e5a223c93300722752213c9310072270a004c1ef0011106689f8858882f1dc447c440d8f961682205c15d0af23f921efc741224d0b3e2bb82ce87ab49a441b84d8862f0e4c1c7867b062d0f4634b824a878b19e465b43c38ffa475a1dec35707790efe1a58176873f0cf41cf43bd86521fac85c43bb9e62078473443a19fce21921cfc26d05e20a8a1cec26d05e20d8c168439b891e461a1ccc15d072f238c01c8922870b0d5c4954325918e23543dd88cc862f15e405d847685a712742d241e9a0de167a043c1e9010d0b3e1c9838f23090b064d9885312d9021e04388fe8563164c28b42959ff21f5a148c1ef03ae3d92143c5930a3109961b2909681ab3b3427f8ea6810f03541ec80210032021a0d0c1df1ec503561c78391034208d435880d4847b4a9c4564235a5c20fac20083f71f2d068606a86b1046a0e441c781a102a30f741f48e8c81ab03540a8423587220e3c97141e7a2420f120d0ce8707ea3a4a0a8c391071e05447458e9107b63a5a0a8c391071e05441f383f31f2905461c8838f1f320f847d240398072017c2da8391071e054414885b70ac905461c8838f0b6e1a1a06ac0d507220e3c0d0414187f20c5a02fc03907b2008400c808700be00e40a88140834305bc74383e31d1105be1f783dd1d1d05061ec85db0ba60e441c7816f1d123a3c1ef814082df0f642ed85d3072205bc1ed83f10c823a4a0b7c3d90bb6174c1c8838f1d0e0f943208e8c82a3017c01c83d90bb6174c1c8838f122a054442c80d50b4e0fcc1f383ff0c823e5a06ac3f701a905461c787c31fb20a1c01c83d90bb6174c1c8838f03ce06847c983ed028319048c5405f80be2452078cffd1715017e24680f100be00e41ec84b080bf24342b8805f02a2148c42c85a68203068c0d2830681e3123401c89150a5a169c42c8fd9067644e448e4039828224542da80f10b5e00e49a1823d046900e60b7803902022432127c0cd033108f62db8e06846b16ac7f241e98722008400c838f095e0204216416f91fe07a429f816e80bf0e3c1ca902d0372017a0f4c915028303c411a8141120a23fc1c788590f863f645a38113013619540ddc4ab08e5050601c814110b206863e18fd9168e1144089414181e208d204fc0a3222d017e2b88cb0807303c40dd833b07260e3c48a81e900722d1c3e287c30f92207442c88af0b4a044c2a585830caa115448291ff137e44e44db4039813607a407881bb122a23fc3a385d30726178c1c7803900be027c4d490810dd205044db409f81e206ec48a81e9013600e41c785830b4a21647ec824f0225017e1c789ad137e11cc2c186550b4a40440894039813603c40dd891502b21cec2e98019014e02a404f805f137e25a42c184390b4a215c42c882d0f86206c7ec8ca7076a114c1d881bf0cae132c35b827b0071017e07881bb122a08d404f80a9014e026c19d885710b23f641d8811322721d3c36484490cae00e67ec81130caa0ec42f887c3076a03c40f481bb122a056439d823d0072259c97e90e9070625e412b899280730e441c78f931baa375c2f085db0ba60e142f18583105a03fc01c800500be3d840d080630c421e2a01cc0ff033e00e43ea877f07761f9211ec5d3003206fc653895c83d307a407881bb122a2d1c3e18859046b08f42d241e981e206ec48a86af11fe0cec1c7809b03d2236c25588d311aa160c2d2885710b222c43e18fd9076a0ec489c81110d8e235c14185230a76236411a9187119108d67ec874f119e059487488cd23ba23743b8819c83d3028c47f84ab120906ee2db838f1bae375414841418d9a3e72078c8ff0282079c07881e9046a216407885b5037508d629e891483d307a40a0c141091a3f64089838f0f8609945a3414190b205040788523122a08f42d141bb81e2148c48a82350b4505062468141120903c624680f102820a540dd8904852b12341c8838f085603c42f187470ba605bc37481410d561dbc3bd891d052a243214bc35706f10a561c786cd1f42241449388f9089e0d5c177894881e303c448a41418ade0502148c5ab0b5e3f92078c48d071e08f407888590f863f640f38287968e044c132c09b049f19542398904847b160c48442358b0616044dd41e786761f0c7ec9161168d03c624681e7121a03c4115c90503d3123c48441e78b4614bc48e41bb889a112c843416f871e0e542b6816f09d606e636381111e9105be1c78395264905461c783950f863f641da83b102221b1c278414187260e3c8d584710caa04ce04d9086820313342678f4881e30e4c1c783950ae213a48ff84710d8e195404d874c81ab0e441c783fd07d63e4a030c03f1b15017e0d485e70aae00648664033897247b48a9403189d6457c276400983d63df2003c051000608ac7dd4003800e00c40048dbf000607e470640038062001c00180091b7e4ccc31490ee801300cc004800700623824001925d04f64ccc3078977056215542b182970fba385c2768d4d101a134402f8e0d0bda40d4316862f0c5637cc99b80611c31017e004800324ba0a5c30787dd0aaa) (ReplayFast.packedGroup 6 0x12d610282451fe612d411343a1865a0e8418b43d58f863f641da8fe11fd9088e08c83d4843b087411183268c8b189436085b08c7710fc06f462f87ca128484e88a6896725dc2598472806b081401a90008c5701c4822461f8c8e18b42d8400f876a003c5a341ff8b2607fa049c6490126110a00cc0192595186600c8d488c2f006496646158032427a309c0192559184600c8dc28bf3006470945f7803248a22fac0190d3117ce00c8dda8bdf00646d9432180320c822f6c0190e1117ae00c8d9a8bd300643f145e7803219122f1c01922e1178600c8c3e8bb700648db45d3803219922e5c0192369171e00c91bc8b8300648d445bf803240c22ddc019215116e600c8a448b67006483e45b18032179a015c019005516b682185d7088516a62d48f0908fa3eaa2d4c47b08fe3c022d0c06b0fe115962718fb88a97161449585a305fa4b421c7c585071d112e0238ed4872301141d7431985be499a01dc08b00760b3600182cd19aa07ac66642cd800607b40fb8d76845718a48e0419f83d6075c6cc403b8076067c115808b19d108ae00181ed1b11067e045819e83df07bc11542c180060b041c88d8c8583085c10a8d1a84a300f400182c11b1108ae0eb8dac833f07ec00181ef199900f600181e303de35ca01dc01900061d1419185670e860c442aa8251035218a41578d4f0bce1aac86b86010d4a1ac4114846f045635c4155819f059a0c6471c8d8d1c7609046b4861b0076388427d803c8633000c18c80051b263654225803b18f21c846c24319842e2fa40f6844b08a2338486c8d12859b000c6f78d7b1bce37b410b803b17da1c846ef419f80de15542b3846f033e375c6f3831921b20b342278d0a86331ab48198dd2833f00642aa856708de1d0c3a281a90bce17a46a783191c22385c70c86b51c2a000c002819f070e190c30d878110ee1ec468981ed21b2338218cc3db07e60fbc18c8ced10da37fa18cc06f08960b3401d8ce4859b000c18885550ac60b3486c84f102ee0c6410b8391843233fa18cc003063e0c44153873f17062fc45fb8bf5212a2f82115c01904a218a419186a50632092c0e782ab17f201a435890330e861d140d485e70c02435c6a7803b0d0e08ac2a5839103da337467a8cf70c3a13dc66c803d807a192a1c8c6870ac6155427480030ace157463780050722224463d454b800636140f68ce484a3094435286b10c4e00ec86b911520a20c8c18c82470a9608ac2b285a11c120fcc67245a187ee0fbc67045658586158c2aa84e9000635cc1c88237182d08ae001822b1b21152e6ce81e119b1094601d82508587075c0f68cd084a30b0c2a585630aba145c001832306220c6435286ab0d62091c11482511b4a36a46dc8db507c611ec27b8c7c84a3159400181d704a236140028d9509ee0f8c60c45658006075c6c28d911b2a13dc11b8bde8a97000c6bf81d71b410b0e2ae85630a961594161803b0a3115963a187410c4a1c522a5c7430e8247822a0c4971f95147e25c853909d113be18d830d053d0146028897721d2436a270ce791cfe0f9473d44b58032182425a44838032120c01742818d720a02269c0571fa61eea266c3290cf9105e16e926e872f0cb40d843958dee45ba00cc01911f2098c462432592ae41dc18bc32d052d08ae0f68cf080ef0d8c269402785e2416a010c365200100663bb839700ee24541ca84cd062e062c20b822b10ae3f5445884cd0032008401380dd217a0c9427089c7130a1eec4aa44e189c225146a8897889c3093c02b893a845708ac2d244d98b0a0b4a0f4c1e92239134e1788422899b23ac12f88c4894f2224252c1eb03de075c7ae4449a0de45da223c0cb1bd1109e0f58004873316148d0439386be1a3c0678cbe8723000c6c28d7b099a364a1c7c7910ea1021e19184a480ef021c2d6807680ff0f941ff8e8680ef1de404385b30032063c0c880870042009c2d480dd07323f94213807f00ee38542438d3680ff00641c88e0100fe37ca167d2ef00090b060f681d703de39ca02fc003044d00e679481e11cb5006600c89150b6a021a00cc3930b3a24dc26984a70b0a1aa416783950d0a1a94350877707061fa42d282fd06c20d7c1ad885710b222c47ec875d0dea00e400c818b08920b044a8894f127e1d3c0e9893c8033167400c8027017e111c80388450a460e3c02f8751125e197449440398b0a13644c0818b007224b21c9c8f909a60e4c25344d9a2fa4c3c3b042c185821692269c2cf0455132e0988176894f0e5449344778b0a1d721c9c68525850e3e4d889d7126a25ac2c28476859f0e4c1c782cf0d521a8496342cf872e1aa4167447788ee167a252c003045111260c5840b0582169420bc5850b0e2552160c85710b222c47ec894322fa0b044eb440b80060c8c188822887db0fb474443df8b42207442e43958ed211241ca815d0af20f7c3a0840b0b2e0c5c2528417094e17e412e88c8894f105c49c8261118d0e561ca8904894b105c22489c3137e25144dd8355094a4c4a1cac39512111296197885910c63f643cc87d722861d3c0d88379136e1b1c4c4898d05ba48421e8c37307a10e5620b844902ba1d0425283df1fca1d94253815d07be123c2c184170b4a215c7ea839512a24acc3dd80c9130245ac12e896a872b160c24785a510b23f641c78395065e1f5c8a1874f0d8e)) (q (ReplayFast.packedGroup 6 0x4bd230fc5a70b4a16142c38bd50a5e2f2a30bc35f092e184e34787e88bf319ec80345e984e617a227bc383010d079627d84f71e3907660ec8e7d03b63cda0ecc1d903ca398a2fbcf1d1e4613dc78f4017802e187a2fac0170cad17ce00b86168bc7005c30945e1802e1afa2edc0170bf1174e00b85f68b97005c36245c7802e17d22e0c0170be516fe00b85e28b67005c2f045b1802e176a2afc0170ba50dee00b85ca846b005c2e341a9802e17020d3c0170b7d00d600b885e805f005c2d9402b802e16c200fc02b002f005c017868a802f06a40d384a7002e1aac3529237006a0d94473825d11e9005e00f855f0422005a017c017067e08d497286ab005d08d61bd82348f03077c0f58e588eff14cc2c18493229a1d3a3bcc34703391d9e8a6916c8ecb44cc98a475d897214e428d475983661852165c2cb058a0c9a3a6c1a70056082c2dd90ed03a11d2613991808e73183c3ee473186964b6a110c22104360b1a396c01500220552395c13524ba11ca004c00900091c961758024805315c4014421d800608721cac58507291c7e0af919882830fc40a0470980063c3a382c0031c79191600190dc835b06b432241ff8a7207fa32ec5990cb913261b984c88033005400c402786c6009a28fc56d0a3d14262bb850886430c5419046f180064392049c46101251b2e0d486ca8dd719bc68446d9800635ca36bc00319991b163198d8e8d6f05743ef46ad8686494a2f2c31325790c8e2fe91ca83eb000c0fa432186460c82240c2750d890da61188681017636ac7c681348357452c83793148323081494840258902168a00fc8e7035606b400f86b700f600941be8698804b0cfc972865500f60da40d581a7044e1ab405d80250bca25fc4b78983119625cc19a8751115a207c0c884d912f5179612c88c0804b1ab40d581a7067e089c05d802522120e0c2f246ad867e4b9432a81ab034e089c04d86ac86d306ac0d6874106d20c9a35bc01f0abf157c47a46ad91be421c48f46998e7e4a322afc25704c6232a00fc8e7035206ac00f81a70d160cfc13282272156062c2af468b91ea098c46040398072075c0f68e6a846b08d400b46878b0a466a1e2c349078917be199878483df0ca40f745e786d60b6a2f2c1ad034e0d0414f45d586da4822273c14d25350a8636382a089b70b7c228c32f1a023fb21e1c7f903610efe19782eb07861d3a1c0d01126250c469008378858314bc2d142a182223f6a0f7cfcd2171067e2bd83be818b1a94124401786fa005a01ec4db223500a62558d1c802f005c014873f0bce00a42ea85e5002e1cfc37581a9034e364c0eb8db6805300f400b85670622155439f81a9005206b40d3802507060a8414f91ef0d561ac42738129018a11bc0cf82c119fe25846c684511af500f600b802f8352069c01e81ef1b11005e1c081ab003e06b4193815d005e005c01280bc877717bc1dd46839eaa3cb2323cf3b042a3afa11ac1ab035a0cfc11a45ef83da075c73a455f867e005c0d581a7004a157c97243178ff20c5a2f3c91911de1b3c48f44c98d2e1d9a229c627109105467258e471ca203bc75040c5808e0314096846f09ce25dc150408780f6021c1b28fd7040a0cf47fa8d6502a2114c7e781b5009217842f4445382a20d9404382051fae089435085e9239e1aac2dc4151810e074c1b28205067a3fd47eb90e9044e19540d985e7244203242f985ef02a2148c2da84790ee21ddc33d86af08a6045450a8a87149e47a4542445388a6161c6f485a305fa0d841ac8859203a3182229c64708a62f4c5eb91a71775114e39d86870d061f1c5e08bd51786168c21c848f071e216417f833b10363f643d58b7f08a61d2c68884c917911a1e39d8bbd17662ec42c2838f092e150421c82ff067621643d58b7d10363f6468884530e9613245da4683a34e2f1c17384971d7203bc73d4647942e286c8d38a0e8c174ca442c45ef836618241b290dd0042191c31185ee82a30cf410282270bce11e40a8416f9496123c5244151810e0d9419e8ff5040a089c0d98fd703a6179c91085f31fba0a34874860902de252c3df87710d5e10cc7c2877b0cf60eb40a882830c16299c63b8fb3191a2efc63f903f10ae1502305c11514d5179e87486a1217a01bc010416f840a021c19e836502de379411a416f840a05bc7e7833d06ca021c145823580f60c9a0b7c365010e08140238fd70d05054611a930d02de054474345b98b72179c0fc81f71cc9179e2dc8f3903f6396a2dcc1eb1969021e19e831f0e7e1d0c00182a10b72021c30286e9067a0c7c001829f06ca0c8c2dc822718be048c34345b98ef60cf418f8003053e0a843a283230ace1d0c2aa83650d1605b422580c3049609142dc85e70c161aa4237468b867a0c7c001829f05421d0c39f868b008204ac37492d923e11a2e19e831f00060a7c15087430e7e1a2c00e81230dd24b6404091f08d170d9419e831f00060a8419187430e7e1a643748d11032a1a2c353c24b246e17ca34cc365067a0c7c19192d9253a47c2345c0030e8a1d0c2dc86a5094d1a1e0018323010e089c341c6a10bd119f605189488cd70ee42958fac8ccb1a046794663841a19aa330c5ff2035197e12787cb0a81197626081450a350066011801d0031195e38687070b61192e2c39036824f0d2c2bd8127232919262c2879122d9) (q (ReplayFast.packedGroup 6 0x37a26ac90b0a5e246a181c00b09aa23940c588f71186241c197873b071a0e2c2c1854110ae2164431882d1fb21e64181914306f21cbc48d44d58b0e1cec0ad838b071a20b442b88c30a82241a257c3c90b8d002e470800b07120e341c5873d0b0a1eac181915d0d0a168c42b88210602230c472818b11ee096c13088ed11d20dc40c8902f120e240c0648772870f15d425c838687371ddc0cd4289897215d41cd86e50ae604a4688828909e1126e2cb84b906ea16c468a8189253604e6290853b20d1002e00588e1027200360068920873715ec25c86e502520e1e29d84ec827304e448742ff8b060e6a09cc925071204e4461838904c612bc47282ff0e9e22b440f818b0a82264217fc49b03161cec2cb874102ba0e341c58987132a12e40948d111322026c2c185410f560e1c42c82ff131e3f6471b92868937126c41a88a922720bfc387858303162642257c9970316253222ac3750e22459a1efc14d11c90e2604f8912860b160c4dc4301871a0e2c0ad85870f550aae2608145023e3cd209cc587027104ee19781b08273056c1c5838d0e761eaa005c00b11c100363b489248017027c4898389071a002c942900f10b60232005c09f1226160427a800b124212bc492891b0df623cc48d876d11ee027c489830109aa0b74175890b11e209b490b400b801623cc04f89130b020e341c484550a0604e415988e503160f7c47b400b895e1cec04f89130b020e341c582ab09ae0c1439d809f12261724006800b071a170c1c581790276062c3de85a30f5623dc44a885905fe0f7c3818fd90e463fb222ac09f08aa244a26bc09f09ae244a257c4af12350c16472815b0f550c061c6838b0b460c1442b830105fe20b21efc32f06090e061c0874e860b0e341c5802506060c143d54387870e0e2c24e83de89af0e241c6858110711156807885b0b450f7e1ef845489ab0d2c2bd84c7013e0e1c1c6838b0b46150c42b88591066135c26a81110d8e05dc3988d3d1bba376441644af895e0c0c3c244af8e7a0e341c4838b0b121bdc41e449b870e0e343f2449188fe066204fc77b013e23da1cbcfdf07690a861cb88f2813f12bc47e891b071a0e2c483849b031a027c298880511c205643b789250eea1cf42c6892105421cbc4169242813f20042b6849b0b2a057c48384af0b6a201c2c584b9007615ac461809f095e0e1c48184ad1f32124422f80ef1d91162e2c586d11235201e24a88c290031dd4400449b91ca241c24d88c28ebb164c3ae48019002242a298c53112151fc627d8962893712544034491870e0e2474b8fa50fde3e620bec3cf208a173400883ac813f1dbc461809f095e126c4d28941133a0d5c066849102f9126e04f849b10160d5c47287f1120d202e4a989c5100f0d543f84805921e14ac48d48038c620aa2400c91b0d0624823f8c0cd02f9163e2e78442813f230c3f8809f0b1d1fc6257849b11f91fbe022806b010512be3ba84af12411fb60a6871125351b461ab8785121d088e36882228f0b0e341c485890dee20fc8ad458f831a2382257c8c3095e162a099c3a30f0a1b1c6d793230caa04cc84044af895e23940c688e10b1e1634483458f8b1e05641ab832f0e760e341c4838b105a1fbc3e087f7114622d44118b4706f23fb48b780e901e61c8c24489bc85430d5c19783a105420c423f5c6c70ea219546d7458f91ee063c25788e4813f0e1c1c5809f21fd05f61c4838b0b1e40f40be47d39f8e00aa257c775095d1dce1c4838b09221222280c32f23ad12be280876f124212bc3b989250fd6246a3b9c7d311ee1dcc49247d386c2164439d815b071a0e2c46189070fa634623f5c73b02b60e341c5882d0fde228c45a91430e42258a3b5c72f228514062c78906895f1404487892112361dec47b8683095e242a341c387071a1b3484987d6895f164c34184b90b16248447b832f123625c43fb84ae8a03246c28089208b171dbc492450182b6162c39d838d07120e2c3f788190ff220ec45685010dee24943b988f7065e0d5498c468382b6148c29e853f121e246c485858b0d061c3c49046838b160e341c486830a02403c45b876b262a2492341c6f70d051f9636684d48e1f0e1c1c6838b0e761b34897882e8d071dac49245c78b32454a148c33d214107ce148868281230db4136834302ba15d40948d11031a062c2e381f3143a29c483580b5015e007c387806f039606242ae80908e1f0db41368a1d20d60b6c38790bf012333ac04886e70fc71b7c015470f84da1ea438745c7831a062c1a1826d025234443d4857506da057488090bf19d6074c04886e70dbe00ac38785c70ef91f7e36393088fbb17040c447d58c2e2b92387c70f0ef91f2e6888129068648cc10d829e812302441b6826d054e012410d89770ba61e9c2788a710b9e156400f820f01b206223e3c1790f8b059480645c79a2a171c32747b1892e2d6a0f9cd1103e6174c05a818b143907ce688834304da04a43d4818b031a057404881f30ef91ea62b986e51b4d1e9e1368fc1054d1e966d584428f430814185827304523fcc024801e8f2313643c5d0130bdd1e261c5838d0fdd1e162b88f490762044445691d91dd10b8617282e115f51e0e58482df165d1ca66238c4b194a1b5465946c58486023c77346bfa2824472345c4050a41195e1ab832f26360de4394872f2266) (ReplayFast.packedGroup 6 0x1f563ea8b26904b125c24e8c629047125c24e8c909037283450786bf142d20662dd83268ecf160c24787668893123c2248056902b1b3c36a8b62901f30d460085fd186d202e38787770d05201e00e80110261201688e8b1890033b240748f0483b307647388eb301ce3bba2f3c1c70bcd1fb6254853f874614fc216410b821609123f5c231078a0d2433b8ff300921a9c87c47e5816a007a09fc4bd027d1ef66368c6b18a10e362f8838c8f73273c80984d88f6f0ccc0b542d38c963f5442b858705a51e6e32a90a6871b0e348884789840a1aa43578d9f045217340df4419883215023c2c5a52022214a3b9c7c31fa11db62c3879b0c951dae04581dc8e1f27bc131870e8e5f1a443db872e8ea31d0c82f438d90f61cba007c38d0765002e005800e8e5f002c418472380162132390c00b111d1c6e005884a8e1f2cac3bd84468d4f0dc40af867b0682081465d90e91aca102c05c85b31fae1a9a381c19921f603da368c67b017641ca0e5c63d039618da360c42b0c6234ba223c4470d0727bc1318b2a8ccb09cc2e0426f840a0dc40af87410b36132434b889b064e400436082c70e3507c6102834706e2057c65d8d65230616cc12586a7023e3f5c137856303e1182e05d9122888f111c5b445fda51e209402b44d58b062d52223c4d516da111c4f785fd16aa467c2a0860b15ad13563b884d48bff04cc45944d593de2bbc26a8b6e8bfb062c5504447888e066a2a6c7eb1fd9140e005833906c216943f4885710b23f544588fd9049e258c98487510d6a186c2f88659108512467fd885888a31a140104447888e1dc45b7444793de111c2288caf022a31245e68491185208141b2903f11461d3c656449189222f32228c447032a27bc228820506ca064455e903f10ae13642a08c8e89ab185c5aa4447888e2da2248c4d3193111464f78abd15de474c228444793de111c1b28b6d157a2b5c19c8451207e0ad418d8b19070642d2228c8570a822d52223caef13de0d7c2238b6b16da2af46a880cb1bd21f345ee87211fb24c22223d2a9088e2e6a227c5bf0f410f7e347848f22890e3600a84c48217042c1c643d785f60b5a1cbd13920220b021c6c07302a90e2e247868f25850e263fb885711460de43b585a286a3214c808844c86030cbc88f8fcd03610a86102836b03a646ec6b2840b038e16fa0cbc2050cc904fe090923a822f002c367805d1fd63d2445680fb022e1e5c09f8b471dca1ee209cc7cd116a258c92686f5026e01da04fc3a72345002e09c891b092204e429185fd013e0d443f683891236065c00589070b060c042d288630f320a8447b43018712241c2c1848f06a204e41c4891b0a66240c47e837b060224821a8c38909aa04e217ec63107ad04e609c85fd00160e240ac838d071626f42c187ab0e761da44e94139872e002c1c48159071a0e2c09c844f0f5504e61cb85fd013e065c00583890b060bf44e0899106761a0c4da8139131606c417283510ff21fec60d845112921f0c7ec881f0caa1b1c04d83b50b4e04442469161134e492482e83a9075610f421f85f509350e5e3b485fc827317f404f8711029a04e44da43018e76002c1c48159071a0e2c3d5852306010bf617e8388860b1f0442b88a3168e45842d2430180160cec39d838902b20e341c5882d072e1f0442b88a302222d1c2d283b10ea2026c24686c70caa452217ec5810609027e04f88e4832f0bf4490873b00160e240ac89070b061e2442c844d05fa2484005833b071205641c5838d0e76241c2c18819115a1d4432a8301032e15343e48b4701360e5c088852307621b1c97b878910b21694246905d0a822342180c38900160e341c582fd12421cec0ac87ab0712160c48342fd85fa140a04fc389013e0f7c227830087bf0f7c0cb444f8e7624821efc3df0e7617fa1efc00b02b20e2c1c683890b0e2064456844f07be1b1c1d885ff813e2482227c3890b0e027c088839712410f7e005809f07be148c141800b02b20e2c1c683890b0e2064456809f089e195408985ff135e0e8c40b89a30972149c4e645ff801605641c5838d0712161c40c88ad0caa044c3c48859013e17fa227c00b0712161c1c5838d02b215343e4816b0136148c97b878910b216942468819115a027c82e844f022626bc2ffc44d1381113e00583890b0e0e2c1c681590a9a1f240b5878910b2169422789028bfb0bf4492419789aa0e2204fc17905fa002c0b2809f032e140e3b689248923140c1c443df8676248217ec00b07120e341c5873d02b216143d585230bfa1f248d9885909aa246c9898533121e23f425c83df05fa2194088923b120e113448143df80160e241c6838b0e7a05642c287ab123646cc42c9313121e13542d285230f9a22d43b083df0922241a2fec00b071205641c6838b0e7a16142a643d7a0520f5c038871c8b930bc40434397801605641c6838b072d04e668a84b90b361c7409c851a8b871c44264458b8e423fb2298c3552569002e0058388801b16642d8818880172384005800d09a90c0e05880b7003d07be2ff85fd0e61003618189211236002c18185310512003429188f10b1623940c588f706ae07bc1efc8e50b0a1d7c88e86f511e60f7c94d458b801614cc47e85850e7a0e341c5815b06f6240c4168857089a241a298c91b0a0714a448744d78e3a171c03880950b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c20181d1026309645724035826227dc27280350b3a20cc144819b0a460d1c2bd815d0cf207640c08ff308810a262728035051225943ea813110660d5c4ab915d10c61e642c7868f0c7243e41e2468b84f217643c64035826219b401a458f947e49fc53d40358b3a00d40cd43858df227ca01ac131006a255c431879910ae22c427283850b1e1a2a1c2c7d5026200d4272873f05560e1437a834702ba1f748d3880723fa0db40a681d319d60b6c93b882f80de16ea403c58514922934525844903e228b23eeca7514f607c41c58a368fab04c44f24783809a05da399ca1322da2832377d08f13d11b8652d8a6122da28f213fc575055621a468884af04fe1f9235eca890daa290a35dc59900e205fc4b285750a7620d487380d703a2069c15591af218a0e1a345c68b0c72015c4f546b7895e066a336c66d13d91a2e2c28a5b14be295c52c8449145d0b8617087828cff06d46f08e2c85b709b416d466f8cfe19bc01542c98592007a336c52f13e518e6515927f146d00d62ce8639006a139231dc19101c1155e389870b0aad10c64cc925d086118e66d58ccb023e139411888b90c15177e70f9213097e1482098c59d033604c40f885df0bd320c459945df84c61f522d6c00323b51416357822c89cb16743be43eda31605041f68f928997052c2d885bb013112be057886a84ff12e42578ea2826318ec098422f893e125c64141ef8aa2130426541318b3a04c43be41d186e21f720c0c965068e05140a585b10b7602bc116413183a209fc2ce819b02ba166439f857b10663d9c41f82fb234a163c0c083470ea604c40bb80af016a110c87c856b0d76141401581ef24b20c6c18a82d5031235c42534131868e05b4098804d0d0208bc18a818884ff16740cd81d10302148c2bd873f0b320d1c0ae84b912ca14ec2b588330962139436d8177015e024c35b84430bae2cd413f801f0b5a043c13992e684ff169c42d87930d8e09fc2ce819b0b32177c29086f50d6618e43998b788bbf01c48fe85df0c721aca2efc5a710b62de45998b21161a1e4c16f8736830315ec39f834702ba05340a2814b0302141c345884b0026110c2ef827920d507462bd873f04fe16740cd8599068e05740e88177015e02d42d8883303b23d9c17d90f9088615ac35d84c10dde212c0f785e90a3a49d48fe806f00ca07722f4c8390b3a0f24035807109622f620ecc0af016a16c42bd873f0b320d1c0ae84b92536171c37086db08821adc318802b0e2e0dc410285e920d507462bd827f0b3a066c1a3815d02da19b441990210882201c8d288390d020bec7a68f8d03a20762220c73f0b3212e494d85c70db615ac3188717005e47f422093488d3315045ae466d82da09fc2ce819b0b3205340a2814b030205fc35e884b00262134026866d040a0bd441c81cd03b119b62bd873f068e057434c822f04f219b425f910e901f16b42b546bd8b3a066c0c0814b028a0534345c15d12ca16ec35e86988d03201c944884684ff09fc31dc59d006a1df22d0c3a92641100e0a5817f0b620b262dd8e60806b36ac05d85790336166434082310592201c20187eb006a16842a38dc7095615843458472806b46947b39275006a47f431d90088b43166432e851b1f72429a201cdab03360b2411886810176051445c8134859308c439f8dab0af216640ae84b912ca13942b5843f087a16c40d3802f079a171a13fc84512ca15d42ce819b0b320d1c0ae827f029a05140a5818102fe16c42dd80af0132159c164832704f23ef42ec859d0972203c28b84e9208616842018150901f14ec84284b102a11af67de8832869f12e42cc85c70a42148c37a892a84ff20ec422859d0336166413f818906e20d3c8fe85850d7a209440785a510ae21644588fd9107a185c608874f18251af625c86bd0a361bd497a88bb103e1364417483b908a16740cd859904fe06241b8834f23fa161441986db107620942d2885711621d7c41e86f50c2e4a6c6088c050a46469a41dc4b910861af48fd851a8d7b161429185a310ae218c45887991076185c5798b3b15c109fe2ce819b030a211425c85850b3209fc35e88350b8e148442185230dea203c2d18fbf10b2304c7ec874f182120d62ba84b9068e057403880df012a15ac3a18003007642ec1e385be8d7b25942ba84b90b320d1c0ae820501b2035c2e081a72506043c18f8273106a173c2eb815d0aea12e418f856b034e1c5c35e8521070e16b213fc59d0336061442289650aea12e42cc834702ba1cfc2b580950886175c336820920d646e4398827f01be01c442187d484ff12e42cc80d90b820f1413982470c8a49ec359929b04fe148242fc14b028a16ec42f486b816a16c242fc145068e16c409880af02ee154c04c4855a06641a480048438a42210c28c48358b32035c41a85c0909b02d4020819e909704c400f80af033d211e7a78130908b16743be82630b3a066c2c787d49087148c37a8384907f008c41ac4c1221d183624b88348b1f08141b8859902ba1cfc2bd88330c1a1a647de827700461304377858f0ad520f6632911d189d20ee41d8c430632315a41dc35716764474619431986520c623f2c0af0fc918361a3815d040a0dac3a88679078a1cc430686ee90732de42978b66906f2d642978b52906b12745a248338cf21cc2418c25b15ed20be5a2861715d1) (ReplayFast.packedGroup 6 0x10bc92e85b8906312fc23341a79062167401a81a701c21664045838320a61ebc27248319062125c24f8b36906300d40d380e1011616742cc90530f5e20961c1804c900f1dc401a47af815a478c8d84711845a1acc1049334834f022c0d3452d9846469c60344b19842197c3d7442797460b845cf913717550b56056914f044214720d3c0350b3a109c3bb8771096219ec246837d07060cfc35d852d045a04d425c85710636081c27287dd032a36ac6658f8d034e497467e84e900e60b5429186f50b4e215c38888588fbb47f48a8800c884f054401a83830b3a1aec59a80eb009a07e43ea86290c82180c21340eb9dea03ac73d47d59d3203ac78347af97aa1db461740f78b4e1ebc07b47ad8e260b5a3d2c35b15c51c5e25f87168e233f547ec87108f2718c493d4041808a0104275472b80ce01ac8a9471186ea1c442c3872a86eb192c17083750e9e2f1430b8bd68ecf053c35e47418dea1d04388c5a510ae22c438847418eda1cde56287358c2e2ae2395cba9173a1d3c5d34711955a258c57b452d806a167435d85471c9a14b441b861710711c0e18d820905aa1b86385802a890312fc24046d5955a033457546c59dda3bd2361c80d08551aee05c86ba8d7b47f40ca87e502da051c3a446bb816602ec34044818e161202257cc45095e2e422bed2b9106e20e40668702817f15f405f90b110cd15de41c92b9049e20da13fd00704fe08a2065c6bb019615da35dcbc7019e2eaa0efc023002a4a24006404d809a07dc0ef46b7840a0cfc8ac900682c305848244681832a0df4006464d832a05fc94d46498fd21916562876d15ed18e606580cf157110362c3840d0c95170e5768ae115ee192457a452d95da14b457341df83be39ba2d0c7510cdd163e2b186c3064d15de0668c228acb30746118c310ece300a165c1470b760b2a1fac40107ea3a222a9d013139d152621580450865143e12486450d6514362a88cce8a17095c51d4107829e051c08344f38592041a278c9df09a6276a271c6e70b410b062a482c089af15dc2f944cb8b0610e42478488847b44d4297823c83731a6c0dc923c895f328c93e8c96893727fc2498a0088ab165c2e14375975a2ebc30b8b9c85c32f0c5ea8617174d0b261d580b908e509fe02490b283b329040ec424d865e0cb45ca41ef81721caa0ecc6bd150107560b09218806b00d45104107859202cc00f40e789e627b204ac5bf005606d4661404d9cf607847ad40358b3a066c2ce8035009a05743a08597097215d42b58965068e0dd40ec8095199621a4688827f015e14ec22a8442812b00d4026859d012a1c442cb837503b21da40ae8741097215d42b5896509e2041c17a853b1a6a039c05d8dab0322138c0ea84e508e5039e4b2834702ba135c12684b1040a036412386b30c8a08a204ac59702ba1d0425c85750ad6259424d809509e101362ce819b009a07c4073816f93ca095c4ef404d81ce19b401a8769009a1bb44f98a4103de05bc37a87110a16048417a8f770e6a1d8c44b889d1f1e3f6440f86e12286169c23d8a7c82df1da4376871d0b2e132468a86810d5236ac0b782fb0f660b5a0b7c12105ea07547c08f5f1e423e4415b816e83df1da437684af0e2207bc17044af82420bd47c441ef8e3a165c1a384c90a3a146c32e927707921f940f7404d81ce00d42ce866d03360d1c0a284af02960764265822d026a01342dd44cb83b2053425781450ed236ac2b285510aa61ed426586390b1e151c287850d1a2a1aa43528135101a010c217458f8dda053409082f50296163c28a8f711dee3e243b18a411f0e121c53d463983664afa2c7c1d90b2e345428b86a90d4a14dc09a880d198d15961a386b702ed122e2c392b085c3147468a90690e39039e01a876901cd0936326928a81cf1674073819a8243093417041078b2e05743a084b90aea15ac4b284f1012a05fc24d85c70e1a01c435d904281cf0d1c01a859701ce0dd4245815d0e8212e42ba856b12ca048427880950936110c38885cf20d6431c0838387113d13c60ec8375068e1c7400684af040e08b226bc3470972057441a9289012a05fc290929f20d6110a090c03503b20dd4073848b02ba1d042cb84b90aea15ac4b280bb1b5610fc6fc8121034e16c424d800d1a6a135c2b2806f0e2211cc17a84e485c30b8458744e58d62252a245c15d006a1d042cb84b90aea15ac4b283470b3a332c4348d11033602bc1ba827f0f4a14ec04984558b9e41ac1d691e709e1039e073826325550936170824c8883053c0a3801e81cf1674073819a849b2c741758af883f70cbc2c18396830308b409a8207036a06cc01585b10b76003425f824c81cf098c01a81810b2e0d1c07382dd05c22c3c89d871123fa3d0c0a682d706361b140ec822c81cf060459784030dda00d41ba80e7013602bc05d80b5104a00342d380c910ba216c3d6879301ee07ec39b40e7806a07641a38ff301ce36ac41285a710b61e4c39a86f51a2a1aa417d8f8081cf1a0438e91fd10be0bd40208ec31dfa039c7414403880630ec63886d518cd100e6348c3d0d9a30e20c0c03503020b7422a8b2f05cf0b9c5874181830220942d3885b0f26215c410803503e2100c5988b27164a2ca45728583019e1b3424590e30e69100e0f8828984b230420ecc6690cea17d43508d1483030aac01a85970176)) (q (ReplayFast.packedGroup 6 0x2fe01a83670b32057c11c8777067e0e0c16586ab0646102c05f92bb0cc2479c374864120d60c9c25f8207025a104429085b1028a317c0c0412d8816057c193820720d6166432e851b0302317c2d840bf806a08e4019877703160b2c355840b07060c8c35286b106ce16643368807067e167416287e10366077c09682a3073e0c6c138822d017e00ac31e8629044a013205fc6eb0ca6158405f42258b3200cc2ce86410932189c31280b304490b2e01a838306ce0b2c8f28599031209fc80a8043094d0b2e4a5827f20a6420a162d1c9107908e601980350cda1ddc40389f713e6161452085a3058e215c42c88b11fb20b14166875b059637a411c89de85971ccc50c42c5806a1ddc01989f314821bb4403859d0706062c16280e7025e0b2c2a38f13085207dc72a42cda2ba45f41af8a0a859719b44fb86ed13e6039c0978a411e263c5c39382c79f7e152c51c42c58cda1bb44f980e7025e290478a40418e56010404042bfa2aa1dca13fd1fd18ba1f7213cc35f145909d60af85c7253601c49a9929f103108962d891b084430e9c21741f98e2e147207bcb1516b244745ae40ad838a02b42418326806700d401982050b3a03dc33d9007081633cc0fc820981720d94102833f126e1aec0ca8665064d07e607b80350066167433d90070172081419f822906ca0e0c35d808703f2090c4cc8789206907e607b8035006608142ce867b19e60cfc114900707061aec0ca80d900421a9423c894a81ef00d4019807b040a0cfc1b280f70ea216741c18087039a073c95281f9048648c435b41f98b3a00d401980f700f6081419f83650ea2073c0e6838300421a8435290072156316c4a541cf86ca0cfc85e8265096a071435e41cd8706062c8fe814d034e16fc0d6c1c70f5903de01a803306ca08141c1808701ee06b485e9231254a1ada0d6c0f7006600d41c1808700f6081419f80cb035a4a9483082790ba21a840df8228835b00d4019860d0706099435086a90d4a401c15f80eb03f21f5207bc035067e00cc03d820506ca0e0c043858f100e16640c580f7217a008406c80f982fe03e40e681ad2165073606c86b7035b005434541a7840a0cfc13f40f986ca081419f83270e86102c33a91f90d96148207bc03503160cfc019820501ee1a8413f40f7806a1664019820506ca06240a5922081970d94102833f064e1a8420540ad84ea071c2274079838a0992019c03506fa0e0c01981a7067e167449b86b10956032c0b98079032a12e429d8575015a106c90d91af09d201a47c684a6815b25942ba853b0d5e102c3588383067e13942dc80ad229e046c21882d51a21032e1c1833f01c24a2493b9067031642cc272882f0a0901e601a8777034e00cc25586af0ee2167449b837d0706123419f8173032a187c42b88591faa22c47ec80f9035a01e4212840f106a147437a91c50aee0b448fb831b06ea08b4556809b12c6032c07b41ad8ee212343bb861f10ae3f5442c8fd90d5e102c358837d07060cfc27285b9039a06b43768f8d04da484c03b41ad8c3e215c7ea857710b23f6445881ad0dea18cc11082c70e0619fc1ba8aad12c6159461341ad8aee108c0d641cd8aee053c16282cb23aa06b61ba85c281f3123430f88571faa15dc17088b101f2191488e863915c505ce357859923fa06240a58835039a139208dc767029e1e0c16540f984b22ab45718359091500ce019803501c2419c1b3859924ee4a240d3833f0706414c0c580f91296013416684970ee21ddc352863f0c7a1aac0b9808f2166037c3758071005612fc28c85210a4614ec37a8557035a046c2ef84af1f7e14b461041738b32057c11681350636082438185bb037e18640c0927b00e212fc15185190a7604b207cc383015a4c448418832812b0f1c312851c806700d43b881a7067e167401980950c1a19ec35d883508e6107c20484210e22147204ac033093a125c01a859d02a21aec5a240338b3a24dc01a837d0706069c19f8843032a073c42380330da215e46d580bb0cf6486c422847500d64462019c0350706069c1be859d126e073c4238079108606543b88095013644ac0b9816d00d200cc29184290b4e03dc00488570196096411288b10d661a1423b917d0dea0b5c2134033a25601ac034809b00f200d43b881a7067e03e42ae81a10afa00cc4ba8009044a0e1a0d0c1a11ef50e1e004842b04364974406832723ce0e1a07cc51d0d861464352863f0c7a1aac2b0856319b6178204ac0350706069c1be859d126e073c42388430ee20cfc2bf8523082610a4004804308f201a407c82e10b4e215c45886a10cd2455c10e91f7051609c404a86c50c6e032c37a911d12c63efc5cf40f9845a1c4435980f90d0a096432287a50c910b86170840d096115fe01a8383034e0df42ce8937039e211c42181950ee20cfc425854f0afe486c03587410a39212e361863f0c7a1054355851d0a32102c11685510ac208242f04847906a405435580430011073e19f815101d601340fc87d50c7e18f43558e29039e102c381829124e5210e2cc91fd0312210c0a581cd0099211629d841f08524a6423980091bca0872361c00908f201ac39586c2908716640c48d81202a010c00281eb107f3bd40748eb8907b3d3423c82a49077405486a826d23a911de2d38857116211dc32248359b0229cc80a48338706) (ReplayFast.packedGroup 6 0x642c382cd13ee2dec56f82d5893a1e12166c019006a161c16680ad0f0a27d432f8b5a859b0d844ee8add15b6127426c880910ae216437c8fd915961d3c166926e85a316943c28859204a2a9a166c2f115910b2e1b590a085933d3492241c5839209220d4c73f02ba0d2c1b5826d064e082c880857b038e07142f981a90066176c33887a6858f157c39842bf8bea132214dc33b06090a4e81f92608477075400f41718a66167a01ac03502e22ba2116c14d00ed05c600c803513d2095456840f186720e5a067c68f09261fa201ac035015b127437740a795b614bc56a4035847600d400c80ac806b00d4053818b0032033c2c1844d10ae3f5445887bb00ae1dc439b8a1a819f2ae4067835d21ee122a067c76d04aa2e62053c019047600d427a8171045a033c0538a27151203c450240a793ea029c4ec422d95a62a740788b5a82e31dc4148822d02e10a46569825513d50a2e4298ad285072b0c4298aaa84ff22c407b4279958214cc55a423d847a110a13bc6e7025648e213acae70a662bca133ca9d17162b4a11ec651064d08ee3bb80348473171459f852f167108b61af83de83970f2c0e54225868a1ea2104c3830b71081e14d85ac83eb0c6c3e541e986c60a420efc0191015073e20487ee839b0cb418841b5869247420cfc32f004900d601a819f0367095c5744147968a125c4f44035806a067c2478146834f214c566419f806a2c942478b26823b2aa45c58ade81ff2c945988785159900d601a80ff15d100d601a811d01fe02b65638aeb015a2bd207fc03501fe0606129825b13b904763b480ff006a04745748b51168a094c30b8a24823b047401a80ff02e74a844ef411d806a1da408e80fe82e327dc12a8ade823b04741c5825315bd051e12b8aea823b094c56940ff964a051c5988b270b061e1401a8acc814f1cec0ac84390b0608f4226885710b220b43e18fd9168e0ed43a783b1014e03fc08e86c90f1e12da0a3cb2715ca1da4599835f0c2504b62c281e881f32c3c37c8b2e8197098456940ad8b061e12019c5db033d008610280ac803300d400c859d004206442fc867b0816082401a801909ee167401a803300320084065833f040a19ec114840b0bf202e40c887770ee20d944fb80f9025a48c44fa82432376206a096c4b902be16642e0832704ee0584626928681f319b44f980e7234e29045298f4913f9032e35d85f8804300d43b880190066167403d8021019604b42e480f8825b01ec1b2833f040a1d440e640f986ca27dc95289db2376071485586b681970d9419f82050ea2073a010c035003213dc01a80330032032c064807b0eee1dc41b28205067e163c096859901b2062c0d386a101f20082096c9f513ee206c1b086ef0915032e03d8365040a0cfc85e86a10196401c114812d03ea021a096c2050452012408fd2a32441041e29d90e6817f27ec2698a00803300d401987710032277c08f89f68033041c01a8367070606cc00c81730a7600d419f80330eee1dc40838599031605c41c181b506ce12e40a380bf12561bd416585170d5618f42038415025a4b248f3828b050505ce01a8107070616642ce81730baa05343d791fc82e700d419f803300321ddc3b88107031605c41c181b5028e05cc0bf9277069e0a4c038904d0106252a0b9c033006a166400c81710ee2041c1c1836703be06240a580bf03020b2c0b984990d5613ca0daca8d141229fc2c185a310b23f6415f4171806a0d9c083838302e206ce2ea814d210647f20b8c033006a1dc44fb81470032148c582818b06ce16741c180bf036605fc326834f0dea0f1c404927b0d361bba083c17101c2006401980350ee227dc103853b036a276c1b090f717ba122c37a848d0dde19ec6fe81ef020e464a103c033006a2c143bb877102e227dc0da92ff0b46215c42c88b11fb20b3410383611bd20894269823b06c2056c39e83630eee0e0c85a826700b229f419a8a3e844b28dc51c874f1455081e50b8a0d0e9e28620dac171006a1dc43bb803313be27d44fb811b103505c600c8035067e0d9c0b8814d23fa06d429d85c72536077c93b83c707921c2c06f85bb0b7e35020dac59d006a16640b8838323fa053401987770ee227dc58287af05ae1bd47df82c7146e28e43678a2a82e300d400c8367067e0bdc05f81710a7606cc0ef817f24ee09d20d9c035003200cc2ce81810dde19ec35d8df88303166401a83670312053c0b9884682e300d41b380bf05ee00cc00c87710b32062c4fb814702be1674582803b0116053c24684990cf62234164843f03be1a042d8801f00e20d3a0a7c4e50099051e1ad8278823f276c08dc4d313d502fe8bf827e803302fc11c80350b3a0e0c1be8937032a006435583230816053c13691d50236051c08f8748829f02fc01988070301046e19f826d052241ac2dd814f040d00662ce80bf032a00d41c182390eee201c01980192576046c41d8181263e0e7208dc0350eee006495d859d126e0df41c180bf0472201c0198181129616e48f882911c5206d438140198b3a02fc0ca803506fa0e0c01988070472006441d883d00d247dc0c040198b3a24dc05f8195006a0e0c11c801906fa201c019833f129616e48f880e1036a06cc0c0916904da0a440b8906b0b76046c103c5570845060633692ff0b46215c45889df13ee3efc02b83851495))) (q (q (ReplayFast.packedGroup 6 0x273c07e405983022d742c280590cee1ddc2b98a5918ca4aac8d08fbf17ca1bdc0ef405996ba111402c815903be0a420acc5230a4e14944f58b5b08ee2cdc255813280b30d7c8ae8fbf0d121a3402c81df13d616142d188591fb21f0c0b291a1089e0cec7f686b501f901661af915d0d1a1a247df86f70dfa056453e805901f905662c291a1194203f62c285a310b23f648ae873d02b20cec1c78fed02020e32057c52916ed01661af873d04060cdc0ac808d22ba3efc1c7885710b2218c34487010cb601643e18101015e03f443244b58e1e160496991a113e90d1629185fe815b14a40564307868a0c1a258c52915dd09d691e8274895f14a4550437797162b5a054c377015111260dc8b7a86d3160426a4143828629c2183c6e524150606131818113bd067e580861716190606183825b033e0ddc0c080190d06160498b876925d60da44f489eb13e627dc22489ec893316144fb448f8dee24aa241c03f219111de5a9861716cd115e4ab8b5c833f096c0c080190e1e16041a989f313ea006426f82ef033d113e5fd918d171d11365fe918d172510e61958adc860f096c4f0421384260c1a218c65520710fc673d8e7f07e239da212c3f50849109e1858f4687eb109c1fa841a884f0fbc1fd83fd1d190fa674c8f2f07d23a3a212d30b1d2d103602783ac87ab01d40a94105820a2a0a180c40d208509a63a9920e834b0b7c13440db85d6036a0d1c1a3034a0162174c6390da90a8636783350ec90a563808b1c85270d5c14a915a839b0a548b140d181a21dec21341b395d62b8c91289de828f2b6c37b8ad681ff2a9437b8aa081f32ddc37b8b6c81a3109c07f814701a22c9403d89e50ede2ccc3ba8b31165e03e4559818d152e2c9c05189cf0b1a421c3e087c90caa22c4457840b223e3fac58781d315f503e63ba8b310ede2ccc59789e5036603e45ee80cd164d06ce102836b05260a8457d40d187aa01ec0d9842505d20d5c13189db031a0bbc4ec80d11292073432a809b21d22782174c59105d210c418083d48863098c4f142e9840a0dac81f87f705d21402212c76f07bf098c4fb41b38eea06ca174c2e905430d0415043d584c627ca0d9c26313e9051e0a381b31649051e213814713ca2b94593876f0bfa2cca1cec42516650dd619d83d4828f109c0a3835706ea095c1ef8aad13be19f41ce437586ea096c08d437584c6277a171c2e31639051e0a3876f15ed051e3b7842081ff109c07f8147164903fe1ba8acd0eea03fa1bac25d06e9105e2c68300881f105c45143cf881e0f3a12ac25513b1109e5a58427087210c43bb8b7313e211343b88b7516e22d5c08a8b070e9e228c45688b10f2e44dc4e78b1b00422a8a226c427087210c43bb8b7313e20454583820506ca2afc3b88b7505262dc2218c427169610c45b9844d16e227c408a8b070e9e22b43cb89cf23e511365a58af1084e2afc4f8877116ea35443e78795251e2d5a21cc439160e04544f84439969610c456c8b7313e22dc4367899b1156207422b8b5688631ddc213cb2d16962dc44f88115160e109c2188b73077e1b3c3a78261157e136c4568ad916361e5c01085ef154510c62138b2d16e22d2c4f88115160e0bac0cd876916ea0d5c93f867d0fee2a8c458843116361be4940916e886300846bc4427965a45944f8442595ca134c59344238b6e3df2210c25b13ed106e7cd8fb107ee3a62207c62b081b18b4819824888130bbc5bc43df95ca0bbc579431185d21bcc1768b2e81532c541888b26814b02a405280a3152102a64ec80a913b9002e07d800a839b1b3c17581cc873b0634549438b96f6430c58f40af8e7a0d7c7df87f30dfa1bfc05743898416007a1c3c5db02ed00861b6834702be08140104385868233aa1bec035101508961368129044a34421a7cfd90f86368a135c341040a017c38f40af84d61c6a010c0210ea219d42df85b3238d0086102836d068e05747f98229081602bc0108327048a03643d0434990ae21644588fd912b6287c4298a5285a331ac37b8c52852f256c5cf91dd1771099e2c08583193902b637b8fbe806b02b401a8b250032051e4f4826115a104ee19783570b0a4c6c32b83890ff222c47ec858b25e900d605681470069045e7f588a31faa493408b8198806b1dc40568b51006a062c2c28019015a032e56889e9233a2a6a01ac771015a2d4405680190eee00d4119858512022adc5a78ad10a0627a2056c0ad019503fe59389e50fea2cc2065c019069e04ec3b4877101fe160c4f580cb164d04ee1a7813b04ce0e142c1844d10c61e641c3832b04c20a5c4f182e513e5099e1be813b869e04ec5878b3306b603e4404413b827600641a4818b04ce160c1684349959a2b4c0c58348869f0d3c12e837c870f09844fb438584c227aa1bec01906eb098c4ee434f80320d3c4f2836784be2b321a7c13b006a115400c818b04ce160c1a482d18eee0b421a4c583089a21643e189dd1522273c3bb8adc86230b945ac426796ba1a1c133430584920aec38e42e182be47f40a682d583d208fc1ce42cd8d4217ca09dc13b059a2acc00c89db04c22aaa166c77102762b142c2801913b62aac16a8777158504ee01a82cd0b0e1dc422a8769003202b407fc5a501fe218c3cc813b0f0a0cac5bb81b1163d04ee56e8adb02762b2a16bcadb17162a92166c79d0eee) (ReplayFast.packedGroup 6 0x208407b858309120edc8d891f91049054624f8497045e2fac1cc8b8c81c700d413d8027001a035c0d680d9024600a4045815f0b3200ec4468571067a0dc422c845b02fe29c41c185c10256407c029828d064e08fc272400d806a06b42b880290eee09ec0138019067a062c2cc877106e2057c8fe838301c600ec446843f087a0034095805d0756407c29186c70dce1b7c2d9802b225a0924314831b01164854155848d0d66054432a8499114a27d2155c5a710b23f6415589f5261227e424c931c8557169c42c82ab045b3f643e1822d26122e045c291a7170d0aae42c87c3231a257c56e422d971211320d6c27b004e00a400c818b006a02b43b882d305d206b41168337092e0aac2498a46855709ec0138029003200d43bb818b045a1dc416982e9035a0cdc24b8583073e02b42d188590f860d1404d80d9058a16641c1817f05561e340fc835d0d56442a1aecf85096607ca162c27b004e00a400c803503160b4c17481ad0b320b121a2cb47260e28a219bc0ad04fe115a162c0d90eee0cf41c182c5050a1a94355863d083a1794239925121910b161b8921f083e0b14164847325761a842f242858706252c10487bf12ee10ba116c27b004e00a401a801905a60ba40c580ad0b3a08b42a3808b1d2e0e0c0fb8f7a845b06b4116838302fe06841558d70845b036411686ab0c7a107421484730f1a35f4167422d81b200261c1800908f225dc1428824835b1ddc19e826d05e208b40a682e1035a1c2c90985550ace08d4225847485d300a400c818b006a02b42ce84ab0d62151c04583831f090b4e13d80270052006419e818b0eee0dc490191fd0706052c910831b018e495416492bb0f1a0924352894a824714ec91e805d0245038e25c8371240605140a5859902be14ec258869b00ba138c88086df0056172c07142ab812a0f1c21985491f85048e091801e850b1efc21740ad8cda029c41b919f015907e60fc851884ff09fc42b41ab85f248ba014c27b004e1674341803500520672056c2851549017625c924a80530dc41558f1b0b8248fc006402780ba02fc0d5805900520cdc178826d06c613d42ce8777015a0ba442b80fd05a6009c10742d38b0213d42d1931309be0b4c5a640ad958202b456242e99faa42d467c89f6852f0ba487b41959586257c547402980b206ac05f805d066e167401488571146065427a85810eee03f40ae848d052e0e2c2d1931309be208c459852319964aa419c854c852f4c4c56040299faa22c4014829715890cde3b8805c843f1ec44fa420f82ba12342c084f52626168c5bb8345154905762c085a481fb160427a81fd0b4500a666b864b13c5009e665877105e209b41b18571067a057468881291e3637c407e80b1214a000c0f4864f043e083c01485d70a8a022403b80270e0a01cc359815308ca0434275405d8356095c0d58059156602fc1ae833700b9111e597828b0ed22cca05fc0bf10150e7e5038a0313f203c450240bf817e0e7a1cbc533166d02fe05f8446853b124c53740bf80b206ac3b880350eee11dc1cb829d096e2c1491e81b9025202fc50443978b0e40dc7ea88570f9a3f6401a8777003216743b692af0a82127c2918397097248f440b8c810fbe2faa23bc1ab0ee211dc08d89f6896f0d7487b8de888ef161c81b8fd510ae11dc95744b1a47a0a3c34d439f873e111a0cfc0350a464ae40cf8278873f06ac02c839e81ff2aac5618abb01fe2b121cfc7710e6e276a1cbc12903290a7653e84d3151909d65ad84d316f5034e255869b07461b7c8cb818080bb37a40698b26801701740058864835706ac57041b38cbe2baa0d5c059088e2ab40d9837d15e6277c574849d03561dc457b41b38b3a06543bb8af513be2bcc556859d03662b1c00c8ccb0c7636ac258860b0a862bb4174829d0d9a3c2a0d9c77715ea161c19c839715da04a413a85870b46215c42c8fd51fb24c24363839f036509d613a84b0888f01643ce419f8ae20e8c25c869b232e138c36f8181846a1f4a02cc0590ee2060202cc05903022b840cf8ae913be2bdc0c58a930f721ddc57a419f8eee2bd42ce8777033e111c2c08af315ee12c40c58a93096e19ec04691a710b22b8c17892fc833f062c00c819e81ff0ce407f44b793be2a4c8d08ac6833f277c5498ac7233e2baa0c0c05903022b9202cc0590302067c3b88afa895f467c580419f80b2067c4f0448f8c7e361a12ccb470226026c3cd405980b21dc412c44778a8220da227c6e7244602f212cc18104b227921c6cb3116522b349068b2e866f14a4597429b85a21ef2148c6fb14a90a2e294848e84ab0a2c5a240ff8b0a0e5a02cc059030203fa101c6f713e503fe07f8b3313ca185c59340ffa01603fc00c818b04aa2a4207fc18b154a03fc2578fbe82e31bdc3808a5082d3160c249817082b32b5489c8ada81fb159c6cb40af92b62c3a02cc18100b202bc07e877713c903f605786170eee2cca057c0fd02b202bc4fb41598c2e15045a8855316f503f612c89f706be1a3c02b88b511761f0c7ec881f13ea0cec7f6833b0b0605a48ae87e913da148c24684930266279a02cc059006a2d144f58b5d16aa12741af88090dee2d62057c585006a1c3c05789e913ea0a6c45891dd13e502be07e8529015e1ee45a640fd86be00d48ae8fbf0d121a3437e80f90b0a168c42c87c32342)) (q (ReplayFast.packedGroup 6 0xa4004800d09ea09ec013859d00d2032406b818702fe06740298a71067a1dc41c1815d0b821c64043885710b204ac13b8a6d116220843e185b301ee0444061800d0b0213d413d80270b3a042c05282d7099603540af854501620c7c2f285d70c7a110c26e8ed11dae3b3c3938ec2821727a454d91a115a102c61b8815f22020a8c14f844300061372034c59d033a00a4004800d09ea09ec0138371067a1dc43bb83830e32021c5368f4b035602c40c480530ab2153c0ae88590f8601a407e80c702160446294810f85ae2d32085c77704f6009c1c180870e320cf42ce810b022248bc18d85e523861aa414285451f09042e3e180c30216029416b81671da208b44ec410b95360ed45a740fd87124882034c15d0b0209ec01380110256488418d84ef05463d4c363852301fa0294034885902a208b207eca9b263a2d3a058c72d202a0554039894a811343042f140538c1a1bba014c053001a13d40fe859d0a86002413d802705f202240f883430052035c06c81870bb602c43b484c9256e45d2058c34305f216743be857b0066486c86080491f0a49ac964402984f6009c01480938b361a5c18284c880530d0c13d802703e20be42ce90bf001a13d41b8877d0af6024c01480b1249e05dc06380fd04e20a3c16340fd86e2057c88082690be5031e34a81c48163488418d820b0d5a178a014c34306e2057c0c180291a72440413484430215024e1a1801300220494910803306364852044c053144101a61a489f680a70034004877701fa215c458827b004e0e0c04384f50ee21c640c5833d03fa16742a1805301b205fc07b805d00d2048a02ec6b10d523e1441e82c925761792029c009031600343bb80fd10b209ec0138383010e3f6442b88b101861dc419e84f503fa16742a1858106e203dc029805d01c601a624b86ee80bb1ac43548f85215e0922029c27b004e0044910831b24aa0b243638e4d018d002602e8009012216740ce805d0012050c048826d04f6009c353800d09ea0dc40af859d067a0e0c8809173059201a42a28089074605fc2e082d50256317c001805280d30cf4136827b004e01a401d81e90416007c09583ab0126317c788408984da15142558089245e007c21f91ad0d424c0a044c26d04ee495436f802b038e043a034c4ab0746468c90f918f1e21002602e800d09ea09ec01383710b3a00240c58d11011242fc17c80b101b207d414640098b3a067402e857104f6009c353800d09ea0dc419e877107061c647a58a6d00d203642e0812b075609dc04980091e2240b401f8561234611bc45986ab1f09002627a859d0a8a002435581a0801313d42ce85450a4609ec01385b307061ddc2c086b30caa08d40e483d3085e20f436380090b4621647ec874b043d072627a87190c6e104c14240698e3229b41c1827b004e167404980690a8a022c0d588b31f0906ae19e86a5225a092418d820d0c524b6401540698ae20e8c08783d300d210bc355863f034318f43e9406980d211e49108f4d09dd043e12482450d4216cc105844f1bf1024e2ce84ab0d6222cc2a2829c80bb09ec013805d01b2035c00684f503fa16742a1837102be05fc04983430af23c6c2ed818b0b82185408790bf22021584308822f047e068416d921b035607243be85ed0ce61acc30092c683931da433b920b1e561aca0d5c6b125ad068613d802700ba036406b80931e36062c1a186150bb61a9c0d5409380ba05fc13d8027001a13d40af859d033a0e0c049826d05aa3edc9ab884e812709ec013805d0b3a06741c187770ee20cf40bf800d0d4e0dc42c084f503fa168c13f88591fb216742a1827b004e024c15581a1092e0e7c162811312be195418d85e5239a1aca049c4f503fa16742a186a90d4a1ecc0f98d7d06b9017602e827b004e003427a859d011348fc78d83430d4e0dc40c580890e3a1df490586e30dba16cc125824906360c840d481c905f2176c9174089831642fc91f8f1b0af20d0c1b8815f0306174c0149101011208bc12480730bb6007c0bb810d0ad6024c359850f055e0a7a117c6970d2a1a8426b877c811348fc78d857906861aa412480730bb608bc00f405d84f6009c353800d09ea0dc42ce819d067a1dc41c1805d0312153c2ad82b305a609b40448fb685a7160427a81fd0b3a06743bb85a304fe21643e183830a86068424b839f068a026c238847512ee1aac3508209039e16a20d0c4f50e3207f42ce85431e4a3ed427f81a10f7e3e92044c84f038e1c5404485d11ba101762ce819d0eee0e0c13d80270d4e0172063c39f076227d202ec00d0b0213d40fe85a310b23f642ce819d067a150c13d802706e201741368149018e0b2462f92551c9a1b1c1cf83b1058b12d451442b3801a13d40fe859d033a0e0c2a182ab89561ac414ec08b1f090a3678d8610845f05dc0868fe2835b495413b87e282a321643e18857116246345a38be312b62ffa091c0c30b3a150c0fe8f7b1d923ed479280a505662c4a071c0c30b3a150c0fe80e2821715ec442873081c7200476480a513d1017639680c700530c6c085400d901600d40af81ad0b3209ec013800d01ae0364091803b111a10dc01482e1019215c43bb801903161dc404580e302fe29c42e0812b00ba0eac80f85230d8e1b7c11781510932126c2d188591fb20ec414e8a7c845f16742d388571162) (ReplayFast.packedGroup 6 0x5de0b38497043e0e045ac416793ea0e044f9415d93b22a9c55284191539056611a84ab08e9055600489e082a70a44545415180ce054a0a7c30b2609047e08f8c730df631520a3c39d1565035655480d516f1050e5ac838116b504e6586812d96f60e045bc412995de2bd41c08af281ab0ccc06a40db8b0e0d5406d412596761ff43a741238eae0a6a08fc4f505a1047619481a4822f148c1fa405380a6034205fc27b017d044618d811e821f12748cd89ce821712342d2885902031f0c7ec81008207497c08b40f181e22a22080c25906e903e6765800481e3467c650406f80de002a071c5870eda140a012c585004903562c085290e4900961ab80248163127405840cf86be033a069c4930999030e7ea88b10fe24932058c78b0b49021e2e6848e80ef49a43e188590a5e0b04111405d8642194a014c59709921a5c359863f010d009e24b80cd0915002e3df878d0c5210ca004c0090b3a066c005827b09ee009a005c00b00ee1da4058800b018601dc3b4803504f6009c1b486970012168c014885710b2218c13687711faa3f643cc80e301a6035428091431f92464416e86c7026e03241e8923506de29c46f0805d0e9903560d38b2481a71da4065c0f1166102c6058803506d24aa42948b4d16ee0d445ac40b1806a032c5b64077801600d40048bcf00ee4aa40a180b10a522d345bb8785093a137a058c00b06f901de005803500122f3c061859d016201dc2d188591fb2038c081819a80ef02c4061822500ed02c6005803500122f3c2ce839b0b46215c42c8fd51fb2038c08580b119ae034c5b740cb806a0da45a48ad706a22d52014c03506d2168c42b88591faa3f6407180290216335c06a40c3801600d4061836903fa168c42c8fd901961da41c680f1065e09740ac40f184ba2b7206ac03516922db417f8ad68197002c01a81fd0eee03e2061c00b006a00245e7827b004e08cc0fe80f10186053c2d188630f32032c5628adf065610248eb40cb801609ec0138233001200d40fe80f10186053c03b8bcf06ae032c06981a922ba24ac6f4820102f5034e01a85a31256215c00688b1100a2daa065c03515820a2c55e40c3801600d40fe827b004e08cc004877701e101de005803500122f3c2d188590f86032c0618777029e0d54087828b023a2d42005c59d0012066c3b880d5060e01dc291800900162b045bb8adb16f20ce406988b316d612ac2a690c31fb204e458e40d3860e2ddc0048ac10ae212e40698fd906ea3fb455286c7025213b2069c587116a1f3442c917d0332169423f8b58801701dc294880b001201dc29481010a6609ec0138365067a035418385710a4612e40698e5316822b3c19c800b162209b417881391ea648cc1a78a98801723ec263827b004e002c15a8a99114604a474e40d38972138c2b880d28203044455e40d580ee09ec01381fd047212ac06a86970b2e41b4383870d046a33bc359863f0be9035603b80092572048c41c400b86761be415a90cf17ba1f0400540778b3a00240cd87710b3a00240cd810101aa0c1c03b810385e209b413d8027067a161c2d1885710b249bc7ec8b7b15be4c244af86c71be22aa203bc0b100ee27dc5f98b5c8203167406a830700122b040808ac50ee2066a080c00915562b0c19c8585234e04942d18ab1067a216413682f11fb206546fa8fec81ff097456d40d582860354004879d01f3002413d802704661dc4078c0ff179e056c2d180f110b21cf41b08fd922ba24ac0bd8de90c3603e40a38339071e3fb408086590be21ad4391872111021a4424287ab020613f43c3913916d503560a1800904f6009c096877108aa05540ad858701aa168c0bd885910c63f643cc838d02a22ddc56d8b1d0e760cbc2809295055a084a0a8c58702a20b940d88501087105565608ab315862aec0fd8ab8825b00242ce819b0286002407f858700ee03c65bc8b7b15be03c45b340778b0e168c42b88b11faa0d84926819912c645f409b86f500ee03dc5f9847f13c604b44f94151963e2c5c0788aca81ff03fc560414f80122acc595844706c22cca0a1c009025716741cd412580121e72091c66d0cbe20da088c2790956067a058c3610161042e5898acb10a62c7a071c283156d03561aa8359161d032e01a8b4906ee2a82061cab7151e2e2c55540c18f7e4704319851c810f0dcc3b18707010d02c61ac8b20815f161413340a584c2278a049c3e71f5102462a882b881133f1492340878642367a021c043153d01a612482450c460c8202ec31b061a4952019c0af166500a612a8b5a801b42dc14a8b78801300a41368009001a13d413d802706e2057c2ce805d03e20d0c048818b2202150c0fe90bf0596082c03480d9030e05fc11f85db08860b6c019877d0bd6021c0db8088810f0a9c33081f280671da401992c5018245ea034c34302be0dc4136910103e201a4049877c80d315ec0d482490d2a0b3202ec02904da003427a815f04f6009c2ce819d070601740bf82d51f6e4d5c03b405d805209b413d80270b3a06741c1917302be0dc419e91010b920024006858109ea0b2402980cb02ba053c42c81c70f860b5c294805d028606b400f922f041646b410386a5041101762ce819d07061ddc19e854300ba038a014c029001209ec01383710b3a01a40f8818b1a220be492781f5244245d41bf92de80d3)))) (q (q (q (ReplayFast.packedGroup 6 0x218c3cc88571162003400c8079013609f419280a50066077a04dcb31163e0b7c192402780a6009c05180ae811b014c017809b014d015e02b81df067e1244046409b8666015c05080a30b0a0e3c2d1865510b21f0c7ec87b70e9e026c4f990070163468456d40a382e6077c00c89f716f2499456f40a180ae0dac05785850b46215c42c88b10f861edc4fa8b77013602840518add169e077c0c18851038e1142057c01916f5029e05380270b0a168c42c8fd90e9e003455240a780a60034553407993ca0c644f1405982be0dac102833f200e0c9c05c80b304e6170403c801e80a71ddc017c00d1441009e00680ca804b02c4006c009001a00940178afa804b002400680af004a062c5578361004e2c02006c00d005f098c012400d804a00bc0298497001a02bc5ac86bf1629014e00680af0b0a00942d288591fb21d3c02981df165e062c053405390ae22c4006802f015e009402b82330032256c019818b15620d8401380c2801b0034598821f001a00bc0c58ac300ae0d9458f80af00a62b7419881c116ed014e057835b03be1c04404402f804a098c01780af004a014c02c818b014e125c55c802500b202bc01780530316029c24b8b59004a02bc3a788a31faa03b40cc40a78b0a169442c8fd90e9e2b6c48b80e31581016601783670049014e017800d004a097c56e402f80ae0dac00680af0b0a08140c8802100a6169442b8859207e3f64561874f1581003605785850012009402b8019017e01640cb802f014e1fdc3fd8fd51162207c8b786f5001a202c069812706f603dc12784970b4e148c13c929b0cba170491f85b081a7002405387fb103e035424b80d281ab16142d2402f80ae009402c8197017e02bc00480a70fee00bc4588497093e03545ac80db072a202a06dc37b166d03560128009015e02fc02b8059032e029c01784970ff6207c069c585106e168a053c26115b649fc564402f8696016490580a700ae142436d85b30cc600bc33b80bf015e161401287f70ff63f54458881f22de169c37a852301a622cc27a815b049e139c13c40d39bf2072c09f8302814f015c0128059032e02fc004810f00b2015c0128197017e02bc1308adb014e133202cc0af017e009401a880b01a60d2c2bd800900ae098402c8ada81a70d5c14540bf8eee0094004834b0af6015c02c8366815f009402b8019015e034c0c880d4815f006405f8ac50f8e00645a88025006a02bc24e85a510c61e6405f8ac500122c3402b83191642008406ac26115bd034e00c87c5017f009405f80190012059c456881f0d3102fe0bc812a804b009400c89f713e605544fa85850e9e04ec45188ad13ca062c7ea88b1103e276c0cc917d0b4a11fc4f5402582aa1ddc01280db017e27bc4f289f313d600d41bd89e7160a034a012c0db13ca27cc336832905d6009205fc11b01b5016633c81b5040a496202bc057017e01640808aeb15de00d406a818b15261ddc57a927d15da06e4573877f15e5040602b80bf00b213d406a87770251035602b89df04c62b92067d04d0d65015e06a80bf00b204b408080570c2e2a743bb8b5b02862d640ef86cf1dbe2b4a02bc101025a035405f805902ca0d7c4f589d90d1e015c0678333024a1fa48ae88b513ce12342918fd90a9a04e20b2c101025a02fc02c89d913da49f409cc77713e9040606a81390201056e5aa8b5906f60e5a092c35f006a04944f7412d817e062c06a812d0273185c12d8b26825b02fc0c58101825a077c080412d81aa02fc02c811b93ca0ef44f9410193ba094c4f240d58032035408d81011552006405f805924fa2d9c3a3827b025a059c5bc8b6f115a06e440f8b5d02d22d0a06ac1010032046c5bd813902b62ccc1a98019166602fc02c8b7901aa2cec5b78b5d0ff60dec2c1881f1ca6168a0adc0190eee2dea09cc01902022aa405f805916ce01dc5bc411b820202fc02c80b1803200d45548b5113ee02bc0584101817e0064210816502f2006480640cb80322aa205fc0bf155a02fc0658735017e046a065c9db017f02fc4ef81b3017e032a061c3350e7a161c0ad885710b222c406181a31fb21d843af838f1fda1bfc37e86430da61cba05fc139017e040432587cd1fb204ac0b384d300322d64580874f04e9059e00c8b7b161a1d3c5bc4139801204ac0b3864b0fa222ec09c9315161204e426981428273002400c813882e7006409641678256059a092c28b13e5046e00c8ac48203046c06dc01913ed032e57b80198012036c08080190196043e1308ac88203040400c81a100b21dc409241018202032c00c81a100b21dc401a8aff13c21a0c13085811592043c1378347152904962ce8191033904063b48019161503fe1a387e51fe5036e00c89e081971dc400c8afa819321641d1810080331da400c40a5959a468454b4019814a067c1a380c904f61dc400c81df02ce0e0459781a104de096c09440c9814a032c57a820516ee1dc459883290b3a00641e880c901b62b0c3bc826e819702943b88b3116ee0d4c59d87fb103e077c0bb914a814b1dc405280ff165d029606583810d9e202c0d2812509b60d4c0b98455014a2b2a0d2c0cb0e9e22b440f877113ca150459341a18ee21e72065c7710195067e3b88a2081e303c45fe419595ba467c5ad4183840a0cfc803807b0b41059e0b389e082f72a9c5bb807716c9) (ReplayFast.packedGroup 6 0x146429e853b015e0474013874705ee1bb40ab81a3037e049c79f4187801e030c0b885990956057c049807f044214f429d845f08d202bc08e8747004e0bdc37681570346373428381d503a105c62cc8371007e40547e28188827f01dc94940bd9a721cb405e40e981d23aac10b8ec681d3085410c8f44810720c411a400f8106003c0c782f88107003c04187710095020e00781710097059c17a400f801e012c0c781b0809703a409d400fa1e2003a024cec501e63e0a007c1b50092061c0e0876f031e0634007877513ea27cc4fb89e513d6105c4f1400f81b20f6402580f501de36fc007813f1ed641341fc8422809703641ec8cd51cf603cc724800f027e41341f8400f81ae03641ec837102be012c88d9205003e215426084bd0986020c300800e838301240c381b501b20f641b881c50382020c30081c71f5e19020ecc0ef1cf603cc72440ef81ea03bc75c41c7836a02bc0e38719001a072e7c181c981ea3a120e3c04901b206d40c381c507b20704041817f0c02256432041c181b207020e2c3d9027e07068269033129506d6256811d036a1dc405781b7833a064401941b58e8e1df40b8c18b009d05ae3a3811c824f3d7c0ed8e82810713840b8816b1edd012602483d90106063c3bb87710e1e0f3c0068719014e0f642a2866b0191020e0d8804907b21a0c1b88127015e16540c4872d036e020c0da41b780920dc409380af0b2a06243418067036b0be40da412780920f641e783d901160be401784ad0a8a049c019846508c601460288134836b01241ec8371015e1dbc2ca84ad0e3200940c48f831d0a43f41f38f78836306c41718b2e83630bbc173413f827e462473b83e71ed106b641f815b81da03cc74f4121831e03a60c58771009f056c064404980920be417b818f02cd01261b89203244e08141ec808b028a052c07e804f095a02bc03e80270346393c01980e91c921ac40248208809f0dc49019227040a0c3418d83d9011605140a580fd060206b43b7818f031a1dd40d88121005e013a0d8cc5f036201fc0d9c6ab08e506c64bb87d8809f039c0ff9263009d06b61ec808b015e009c0d1802e812710cc04980c280ff10bc03f80c2832f02bc02c80f1035a04940cb81af84c204a20d6c0f104b602ba0d5c343070d05ae1ff83e71ee5044e2b8833b0f863f641ba816b0226158421841a9829a47f42e388032535030e0d48b230ef6030a0d4c26313cd069e1d585b0826f16441b08fd5116249343af9315026e1bd43ae868282330344075811902150666040808b00d610aa0adc0d5015e056c0cc80d2820f166429d81070d361e4c2e341a5886e0e4a0ccc0d10df20d6c053858d0ebe22d47ec8feb0239040e1508102832b01c47f7411d815e032c01380590eee03c406a80eb04c2096c094812504620f1436381af023a1f9c18c4097812e0c9a019c2630065060e18d922c8127060c0ca809303323a420d1c0eb05da03220d0c6d903c21b5a0cfc1ed1cf10086010819c825f0bd4073404f8a3e013c7ed40e78dda04bc07381d91e2504fe7b58f6f07c239ea093c07d028639e473e83dd1ced045609f811504ae049a0ccc19507ca3a6a0cac18301260fec1f18e9281270ffc1fe809283070fa4797840107d63e9a0bdc2db07ad05de153826d05f105c61f3904a828307947bc407f82e20fb40a0807e82e7445403a91a282e30fb40b883f307b63a4a0b8ce8d07ce3e5a0b4c6f706ae22f2091c123023e31b20b3c027015d059603b856a82bb12a402c415b804e03aa0a9c3f302a5016e30e805b078100260048ba482af00243944155801218ba0a9c00902ad050e0048e0e827f0024607413b801244c209cc009176d04b600487fe8257002455f412980122b62093c009146904960048af08237002461641178012128a08ac00914b9043e0048534821700245b041018012309207bc00917a103c60048b2c81d7002458340e38012244206dc00916d103560048b1a81a700245ba40d180122a8a065c00916e503260048b708187002459e40bf80121282058c009192902be00489f0815b002461540a780122d5a052c009193d028e69783c9085502862b691f48137146416c851a811b16cc03cc321049501de3a187450055016600480d080af191c10b82191d51014e212811700a6106c1f98f9e80a70ffc976403380122f9c12f8a5c805f03ac07680f51c9d009e0048114804b05c40a9400d93a20026004800c803308141a0826b0eb2089a006c00d0066006401284af15910066017802503be1604006801900a6015c29185250a4e05545818afd0f72009c57f4053804a00bc3bb8b0a806b102c02c4033804a0552006c025001a2a5200cc019004a2c32013c1330ae20e8c085402580a6009c291809b004a1614019803500ee077c38780790ae212e407881b906ea2c1442c85a50a82127c63f40778a46003427a81fd11662ddc2b880c9041d00d604d8025006601dc294853303be1c3c01a808d03721b3c5828edf159d02360ca89f4806b00340bd89ed15aa205476f4033806a023438740258136006441c8e5300660094224870e813700340ae408d89be14a43c88b4c80f300340564033803214a45bc402780a602340138585014e168c42c8fd9006601e402b874f016227ca03cc5850b46215c45889f5163e46844ad81df15b900ce2c285a310b2)) (q (ReplayFast.packedGroup 6 0x4540198205000202740cd819d030a03641a3803d002a02d407f8227043a1a2c3519000807b00cc0ce8347003204540cd80d701b20614102801f007a05b402f8160807b00cc0ce8dab00b1006608a8033040a00040b3809d033606741b88063068e4884125855d064e004403f86a30451000600081150066081400c80b70335006600c8001007d006600081430066045400c8fc30096076200cc2050286004c00892a5003211e43bc822680031dbc000803d009a44ac024404d85f2013202ac06d00aa13ec27f8f0080ab1e8c76e404d807a019400086830ede06c402a4001807a1dbc005853d0b260be43ba804d20ce06c40b481ad2256019c395806b0a3a00040fc8fff012a3eca026c2f90b26002c29e803d0ede06c4026808108f23d340229197238201bc050800080df00140eb8f5a809b019403380c700d607e201ec00b02d6023c29e806f05f200f4026408f85f21dbc01e86830362023a02ac71900aa3bfc0768f82811f1c6402a8f82809306c417c86830e320154024400183620be4000803c80db3c0c78684f91dc10156131811e807f00fc02c403d807a12340d881d8807b016401f80550362016424680bb00da05ac047803c8177098c098406d81ea39f4246816b001601b40388e57012639e427c86830ede164c04a81f880ab01642da803f9a4e00ca000c059088a03cc246800b007e10a420f841301763adc0ad800100ca11e47608ea920ce090c252403f80b203b400580dd1f8a00fc8958ef7215e0154035806702a63bac7798edb1db2188427c80fb17b61a0c409851d21a6411c09e8157021e05e477884d103360e9477e877520350376079815b1d763f0c0328f4d008a3a9475a84cf04c62ca205dc42901da3f1401f8ef9215e078c775400b80b2002c0db811480c70dc491381888033076400c82f2807b003406e400b8016003e1318366801706c404584ad00160bcc0ec80bb0cf607bc205816b001e064c2ca807d1cf600f473c400f80e2003a01eccd301fa041c0678e7d1cfe39dc01e92d48017022c256816b001640d483485b50125002e0d8808b095a0be40ec80bb02d6023c33d86a524d60c8c32086270c4a064c00580df00da01f473d8e6b1cf23a047428e57025e08dc15b84ff00c502de1b880b70312470c2ca816702860bcc017416b85f206c4017416984c60a220b2c35f24d9055e267810e82ab01ac895415382da495a09bc1370fed05062fb81411ee213fc7c5414189f205020a5c199008d05163bb80ca806315b4018413f8b1205a2087c3d9021d030e1fb80c280fb01f4061412f892a030a093c3f30185048e1fe80c2824314ac061411787d6030a088c3e70185041e1f280c281fb0f8c06140ef87c2030a073c3dd0185033e1ed80c2817f100406140bd87fe030a04fc3fb018500b6820802c810f12ac04340638c42018a03fc313022101d603b85e080c7018c0f381c280c30fbc061405b847a15aa029c09120e611d428d843d0dc1013e00281ed1cf5011e0298435018500b61e98849048900a61dc80c280033ad475c83db08f60004724805b102220ac0778116800311ec1ed8d05017e000441488271d7a405c84485fb10823aa43788eb0800302fc0aa8829000210ea012c67b0069003e29b80ce801b048400685950b3600b2006c029004a11ac33d800f018612ac1b8800d008e063497d80bd2346120c0c44047801e030c255802508d600a40068047024200b2023c4c90d561b02006c02902420094235846108da19ec33986770cce003c06184ab02be003411a80770bc215ac25d854309920dc40c692fb017a40a40c4844b090635f403f869f05f206c46cf84ef009e039a006c5b50c7a1a540af877d217e1324006856b0c6601fc124803f0b8212f42a1402982420094235846108da19cc33b8667001e030c255815f0b320afc01491970a7a1df2014c673027e08d2012c00f018612ac005802907a6011c0c5802500e2099497d4047801600a41e9800f018612ac1b880470b2a018403a818901b2065480090c90b6a120c04f407586e202f403a87b51fde40ba030c18d008f002c014800d005900a600780c300160f2425587bf225600a40238061015e009c17b894a80c30f1c2cc815f0ade14f432e8061086a07441d2845f0a260592023c029001e030c00587bf0b3212ac20884070a1a146c3da80c48053003c061800b079244ac3df8029078e1664255837102be4d4c28885dd0a2a49ec88d9203020e10d4023818f031a1dd417c81b10d4a4004123844b1afa46fc09780fd04c6100a07ecf5f03c23a0a023c0af023a009c3a3815724e20eea014c3c7095600a2016c16b0ef900967f7913d205100362cd82fd0991002e023800b001e030c2558371001a1dbc2ca818f031a1c6434182f90362487c05e818921924814016804f004a09047c18e8502a63db2027c7190396098c091400d808e002c00780c3095602bc01381a305ee00343b88032801b04743a380af0e321df4006818b1f06487c0e4400b832208148ba804f040a02dc00780c309560dc42ca818901b23f142da809300161a9480040b786e21ed49134047830e003c0618171095603f41d380b7008e10b491e853d015e0474013874705ee1bb40ab81a302323c4a07ec0c30c7e18f41b881270f6a052c0a280fc824f030c0b8859906e206240e88d710982) (ReplayFast.packedGroup 6 0x774128831d003e00b40308466805b0be40868109084e019a00ec011012a001c0018081037608d496e801d07960f1c31881bb0cee19ec053843f0102019420984a705f20bec13681ab1e9a052c0c98f1106da4aec00d8043204e00b450e400782aa012401e8033000e00440408047074a11ac35985b3143900f60aa803300060822019c011080e189c040803180ca18fc0c040078022020403280070062189c3378fc70c7e00aa018c155000e0044040801d8092011a003c1cf000600442038065010202e40598405074a117c00383d3063a0e8c00e83cb00c2017200ec1cf08d600442038065010202e40598405074a117c0038fef0d65001e0529241079201dc11d4003803a25dc019821b002200c4003925d0e72000c04a8dab00aa0be2019c01d12ee00441d28081007a0f1c1e58032807b0194015866f264d00ce00e801100623fbc04086b30cf625da00ec0110062020400e83cb009211e4023401d8022020400e8031005618240dd8049014602a200ec065003900c604080650c4e101c301802b003b10f47e3830f015d001e05580490022020402380071295005e01586eb03790046024808b002200f431386410c061ac400887db206601240184011a22a00442318017012a40d400740118022018c3594011a066073c4a580330c5a00442e7860f063a025404e82f905f61a740e9800e802314dc008801d1b06029481981cf00660ecc05e807b1119005e3038016819701dc1d2803a815344ac023404b885a012a02ec06500ee40a4015801d087a477a000cb590002025404f809d10162c9c5ad8b5d065e0172000c09d012a032c06680a9032627ac02c8ab916ba0004580826119962b4a054c0cd013e00640548059153a06e45ad40a980c6012400c807f019a12e4065809d013e06a405480cf00b22a745ad8113062d033e651824d172231641ba83c2819b0254066800b13d503364f5809f16b6032c04e8ab916a62d741aa81cd04b61f5c95a8b15081e2baa065c095164d013625f804c8013011c0048092819311fc77940c788f6121c77a40c3846a013204dc0a5013502fe04b8188817b10f421f802b079a007a05bc203005d01f6017807d13b227944f9832d00bb0bbc09f4055870a064a01ac13501d2277200dc2fb05b60be2009c1b300b1002600980092099004e02a817d007612e405280a1006a15ac00d83ad081a004400940558eaa0af41c883af0b9a15a40494051852e0152025c0510096014402e8e8b019e3a4202ec0510222049c7ca404d805616cc02e4031859e01349644013814200c401a8013101d02d603281631fe10096302901a8003009400040b1850e0002018c031000102be80c8000815b07fc00040a7a0460002052c593000102862b68000813f1dd4000409d8ede000204bc595000102563bd8000811f063c00040818952000203fc5af000101962b7800080c716dc00040618b56000202fc2b10001003e00789dd04ba2792024c5b5000100f6031800080731fb40004027807207dc3c0400980223d02000c0af004e03ac01e812b0002062c06880a700120124069811d01aa45e4064400181e206bc01e8001025500f601e87690192032c01380eb00be0efc078405f8ee200f6069805f01960164071802701d6032408180d1014e134c09281910079017e0bc839a809b048c0308e5d03ae39b2025c12301fa01847434035806a012c70580bf19bd012e091809f19cd00d60328ce2804b04dc93f400980920134025818b01a202bc004815f007a1ddc205802500b2034c06584b90b3215c401a80a7037215ac092812f0349013601e821100b219ec094404b81e21df40cb92068013059c00480d1009a012c085400983160022026c145001100fe5618ac115760a4c559400982ce03ac0788167001200fc06580d3032e04ec0688119074100fe085819b015e49f402c80d104c200fc0944009809a0024012404d809a012409d80f102160324298812a809b04b402492968013002408e84550ed2013409640098ee204ec03f80810092002404b832f011e017c0728094812f040495a80ac812b02c495a80a4811f01243b8807f01020024197813b06f21fe47ec8fec81031dc4078407f8ee203c43b884550092042c09c813b256a032202fcabb0d9a03da02dc05f00b500fe057818b01e2064401f40198316063400c406f8a16298a028c0511f323a2408b8f9280a3014406180ef1f49014674780e71d2d006e2e680510036410a036c1b3008d019e0bb82fa80cb381c05e8e1a80c716dc023405f812e15aa028c5cf0752110a026c2570235012e93e80ea803300640574049815e1dc400c403f84b60492012c77b004a00f6094825f015d00960a280af004e036c3b880d301d6029c01e818b01a2009406a835b24da0322012c18b01a2016401280c902ca049201ec0af0256033434980c880670b0c0d0402f805e0f7c599402f8ef6034a016c3092251008623d847d1df5002e00c80bb00b2002c131825f159a06343f586a7152e2cc493e8afa803300cc000c0bb00420002005c26301e2098c59480bb001e0634102801904c600041b68059152e12b433d876f0d4e002c17d8b2f03de2ccc57d8683005a0bb4367802f02422262017d29d0a7e0764859802e8033098c3ba8b30802b0144239400b8a7204cc0d440018002002c0ae81670032))) (q (q (ReplayFast.packedGroup 5 0x64c1b880210116018c025817f01b200c434186250c52006c0bd81b1028100c630086ab01361474312802880431e7c8268071017d002602480630116024c004802100060aa2010c00f0326007c1b88063011601240498031001200ec8198047017e47f4289802105f23c9c3b54031a1fa18ac05f402f8326003e0078058805b022c0e7806b078e44ac11a81ba80531584026400f803e0644007401b85f20db400d401f803e023c05d816e804f028425c80408043025c05a81a6800f018c3529115000d007e0008095013a0084278801e8043025404e8263028d007e2f4806e803b015c0ec89dc80071764001401980ca41c423a844100a61c4c8c94017a5e637841234011a13625dc02540078002001c7b780c71efd001e01080c91ee900162dc86a5000200140278007033e3cca003c47b1e7a07b4740400583d607dc00280111cbd000e04a8049000e000c031804b0126005c00c86290c4a1aac00f801d00520eac0138ccb001d009e17d8999004d00a6001804900c6001c0258093002e025400c86250d56007c00e92d51e3607bc007401f815a017c9748090803b02540248063002e064c001800701260064312809d0002202c014800b003a02dc74a401d812a005c405809d00f90066031809302ea012a00bc0070092000c03180930c7a012c300801f08be030c1d380390002025404f86a52582005c00c82fb0622009c0279311112600840cf4019805608d403286a500c2194c00b8861237e05b4978401188f6399a003c049000e00748338097005e06241b68d2906120c4c047925b011600640088003013e00b417c842b07462a0c70f925d094d00be008808b202a0e9c0018049004610aa00ec049003a202c92d8151000e419c04e8003005e451c028402f800e025450e809f003a022c01680950d06000c0088549215e10ac1d18087000e0274375802b0c6e1bd414b802f17ba00fa016c011010a008a00ec011003a021404580238c7a00c200ec0490116025400e80030022152480a80b1012219ec0038a1c803b001c89281931b562872003c007008a022c8578fc3074a16cc124400780060044003808b009210aa003c011010a001a008c0810115001e00385b300220924115862906d601e2008cfc5015e10f4015863d0115001e31f808a8007001c00880810006101c0d94003800e004400e83a5003e0f1c31a8002803f0194015843d02b1000e008801d039e000c18e83a3074a001c040801f20e600dc02e401f8022025400e81cf0006077417c82fb04da094418e83a3074a001c04f86e9074e117411a86310796007c01184c508ce025c1ea801b0bce0c540708098803f) (ReplayFast.packedGroup 4 0xbe40d8801c8003002400f80630c7a18fc03b80010822101c20a800500e2114c80180a50d4a1aac014802f06e2001c6cf831b061a01fc02d800d00d9001e00f8001000a114c004863f0c7a1aac01480a5080e1044031814d0a361c2c0118058800b00240008411003e00bc20a806306e202fc0b991fd0f7e0312000c00f0326018c00080090d4a1aac00282fb003e057c31f863d00ee0be40e980490022003c00380130016277401a80f908f6005c76982171d5d005e10c82151ead004e0318fc5240a012a002c04900b2007c0038013047e49ac35586a506e2025c0af80090c7e18f403180650b7a05fc0158751029e01d400280151f8a117c0254005801218fc31e86ab0d4a007c0038013047e16f4015926b02fe057c1b88751029e018c35c8daf013e003c008834d054a41fc00240138d4a001c00f8371012e002431f863d013a018c800824700220c84009817f030607e438c81410d05004e00f831103620a0400b40078092001c0428063003e0dc405f8d810025001e031801f06e202fc0af804b003601cc15787090576007c1b880bf001218fc31e808d004229b418880068043007c00781050d4a001c12584ef0621006e3528249003d0026007801f00c6022c024819306e20024010804b0c0205d42ec862900d2007c0248009001e)) (q (ReplayFast.packedGroup 3 0x12400f83710006001c005c0bf01b2002c1e9902b02f5001e024801f02fe052400583d3000d002e000800900c60a64049400782923fbc12440038012021c000806305f2000c832872d012606f43df81dc8007007c04e871903620be43418371017e05040018848800b0124000800f00c6001490f800705f20164259800b0182129a005c0490002002400f806302fe40542a480450f7e06ec3508248800f001400780970092009c90f807f013e0004004806323fa05347e1854900b23f0c022806308e202240169193004a1202002c0590002018c024804712ee0024920809702be007c1d280cb074e020c014911b0032) (q (ReplayFast.packedGroup 1 0x57c0008009003e018c024800300b23ab433d80150d4e07bc34a840b001a02cc0a585d3074a446c01480048007000c02c4005803e0dc40054003800a) (ReplayFast.packedGroup 0 0x2540078193012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29311 : (runProg 6 (evenMask 217) (s29311,get4 s29311 0) p29311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h46 h64 h72 h76 h80 h88 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s29311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z4760 u72 72) u103 103),Z1042,Z1042⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3820,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1329,(R (R Z4886 u72 72) u124 124),Z1329,Z1329⟩,⟨Z1989,(R Z5766 u103 103),Z1989,Z1989⟩,⟨Z2780,Z6835,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4085 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1472 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z756 80),Z4416,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5090,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2383 45),Z6370,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7709,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,(R Z4802 u72 72),Z1138,Z1138⟩,⟨Z1860,(R (R Z5563 u103 103) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6636,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1355,(R (R Z4915 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2051 u56 56),(R (R Z5835 u103 103) u124 124),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6893,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z492,(R (R Z4115 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1496 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨Z3055,Z7350,Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4577 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5225,Z1737,Z1737⟩,⟨(R (R Z2457 u16 16) u46 46),Z6416,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z4831 u72 72),Z1187,Z1187⟩,⟨(R u109 Z1917 109),Z5610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6692,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1395,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z6988,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4215,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2290 u76 76),Z6154,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7523,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R Z4643 u103 103),Z936,Z936⟩,⟨Z1788,(R Z5282 u124 124),Z1788,Z1788⟩,⟨(R u49 Z2496 49),Z6508,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z7844,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1215 24),(R Z4857 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1960,Z5707,Z1960,Z1960⟩,⟨(R Z2756 u56 56),Z6798,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4051 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1417,(R (R Z4966 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2176,Z6000,Z2176,Z2176⟩,⟨Z2989,Z7066,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z7589,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1822,Z5434,Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z6546,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R Z4767 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6604,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3830,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1337,(R (R Z4901 u72 72) u124 124),Z1337,Z1337⟩,⟨Z1999,(R Z5780 u124 124),Z1999,Z1999⟩,⟨Z2802,Z6840,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2222,Z6062,Z2222,Z2222⟩,⟨Z3038,Z7154,Z3038,Z3038⟩⟩,⟨⟨Z776,(R Z4440 u103 103),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z6380,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3324,Z7715,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),(R Z4811 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6654,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1359,(R (R Z4920 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2067,(R Z5851 u124 124),Z2067,Z2067⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6948,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨(R u29 Z1501 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3062,Z7490,Z3062,Z3062⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨(R u80 Z2468 80),Z6424,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3382,Z7776,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z4840 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1934,Z5638,Z1934,Z1934⟩,⟨(R u113 Z2713 113),Z6720,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R Z3992 u72 72),Z300,Z300⟩,⟨Z1402,(R (R Z4953 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨Z2947,Z7009,Z2947,Z2947⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨(R u93 Z1535 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2302 45),Z6182,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3176,Z7539,Z3176,Z3176⟩⟩,⟨⟨Z981,(R Z4664 u124 124),Z981,Z981⟩,⟨Z1800,(R Z5295 u124 124),Z1800,Z1800⟩,⟨(R u49 Z2502 49),Z6516,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z4862 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R u120 Z2764 120),Z6803,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4063 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u20 Z1424 20),(R (R Z4970 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2183,Z6008,Z2183,Z2183⟩,⟨(R Z2993 u124 124),Z7091,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4360 u124 124),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1583 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),Z6276,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7688,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1826,Z5464,Z1826,Z1826⟩,⟨Z2522,Z6554,Z2522,Z2522⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z4776 u72 72) u103 103),Z1095,Z1095⟩,⟨Z1852,(R Z5539 u124 124),Z1852,Z1852⟩,⟨Z2575,Z6612,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R (R Z4906 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2034,(R (R Z5793 u103 103) u124 124),Z2034,Z2034⟩,⟨(R Z2810 u56 56),Z6849,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4101 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨Z3044,Z7207,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z819 80),(R Z4523 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5171 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2398 45),Z6388,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,Z7730,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R Z4816 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,Z5586,Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z6662,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3880,Z282,Z282⟩,⟨Z1369,(R (R Z4925 u12 12) u76 76),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z5856,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6960,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4160 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2256,Z6132,Z2256,Z2256⟩,⟨Z3072,Z7498,Z3072,Z3072⟩⟩,⟨⟨Z908,Z4616,Z908,Z908⟩,⟨Z1761,Z5249,Z1761,Z1761⟩,⟨(R u128 Z2478 128),Z6432,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4846 u72 72) u124 124),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1943,Z5657,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6740,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,(R Z4015 u72 72),Z315,Z315⟩,⟨Z1407,(R (R Z4957 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2152,Z5980,Z2152,Z2152⟩,⟨Z2962,Z7025,Z2962,Z2962⟩⟩,⟨⟨(R Z559 u76 76),Z4248,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7543,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4708,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5304 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z4867 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,(R Z5750 u124 124),Z1972,Z1972⟩,⟨(R u120 Z2771 120),Z6811,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z366,(R (R Z4071 u12 12) u76 76),Z366,Z366⟩,⟨Z1440,(R (R Z4974 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨Z2997,Z7118,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z710 80),Z4382,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7698,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z5474,Z1830,Z1830⟩,⟨(R u49 Z2527 49),Z6570,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),(R Z4782 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,Z5545,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6624,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1349,(R (R Z4911 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2041,(R Z5823 u103 103),Z2041,Z2041⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R (R Z4110 u12 12) u76 76) u124 124),Z478,Z478⟩,⟨(R u93 Z1492 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2237,Z6082,Z2237,Z2237⟩,⟨(R Z3048 u124 124),Z7285,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4553,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1733,(R Z5214 u103 103),Z1733,Z1733⟩,⟨(R u109 Z2421 109),Z6408,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z7741,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R Z4824 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1873 45),Z5601,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,Z6676,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨Z1382,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5922,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z6984,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨(R u29 Z1509 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2269,Z6146,Z2269,Z2269⟩,⟨Z3105,Z7516,Z3105,Z3105⟩⟩,⟨⟨(R Z930 u84 84),(R Z4627 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1770,(R Z5255 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,Z7806,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z4851 u72 72) u103 103),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1951,(R Z5686 u103 103),Z1951,Z1951⟩,⟨Z2743,Z6793,Z2743,Z2743⟩⟩,⟨⟨Z343,(R Z4028 u72 72),Z343,Z343⟩,⟨Z1411,(R (R Z4961 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2159 u46 46),Z5992,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2970,Z7042,Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3228,Z7559,Z3228,Z3228⟩⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6541,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨Z1304,(R (R Z4877 u72 72) u103 103),Z1304,Z1304⟩,⟨Z1976,(R Z5758 u124 124),Z1976,Z1976⟩,⟨(R u120 Z2775 120),Z6830,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z406,(R (R Z4080 u12 12) u76 76),Z406,Z406⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4979 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3006,Z7122,Z3006,Z3006⟩⟩,⟨⟨Z724,(R Z4392 u103 103),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5055 u12 12) u76 76) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2364 109),Z6362,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3306 128),Z7703,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z4753 u72 72),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1834,Z5480,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6578,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),(R Z4761 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5520,Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3821,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1331,(R Z4887 u72 72),Z1331,Z1331⟩,⟨Z1990,(R Z5767 u103 103),Z1990,Z1990⟩,⟨Z2785,Z6836,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4087 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1475 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z3021,Z7143,Z3021,Z3021⟩⟩,⟨⟨(R u80 Z757 80),Z4418,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5093,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2384 45),Z6372,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,Z7710,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R Z4803 u72 72),Z1139,Z1139⟩,⟨Z1861,(R Z5565 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,⟨Z1356,(R (R Z4916 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2052,(R Z5837 u103 103),Z2052,Z2052⟩,⟨(R u120 Z2869 120),Z6894,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z495,(R (R Z4116 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1497 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,Z6096,Z2242,Z2242⟩,⟨Z3056,Z7351,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4583,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z5227 u103 103),Z1749,Z1749⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6418,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3372,Z7761,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z4835 u72 72) u124 124),Z1193,Z1193⟩,⟨(R Z1920 u103 103),(R (R Z5629 u103 103) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6696,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1396,(R (R Z4935 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z6989,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨(R u93 Z1532 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6156,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7531,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,(R Z4644 u103 103),Z962,Z962⟩,⟨Z1789,(R (R Z5289 u103 103) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2497 49),Z6510,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,Z7846,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z4858 u72 72),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1962,(R Z5717 u103 103),Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z6799,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4052 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1418 20),(R (R Z4967 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z6268,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3242 128),Z7605,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z6548,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),(R Z4770 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R Z5529 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6606,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3843,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1341,(R (R Z4902 u72 72) u124 124),Z1341,Z1341⟩,⟨Z2001,(R Z5786 u124 124),Z2001,Z2001⟩,⟨Z2803,Z6841,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4095 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2223,Z6064,Z2223,Z2223⟩,⟨Z3041,Z7155,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z806 80),(R Z4483 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),Z6382,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),(R Z4813 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1865,(R Z5578 u124 124),Z1865,Z1865⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨Z1360,(R (R Z4922 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u120 Z2068 120),Z5852,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6950,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z505,Z4134,Z505,Z505⟩,⟨(R u29 Z1502 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2250,Z6120,Z2250,Z2250⟩,⟨Z3066,Z7493,Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5234,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6426,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3385,Z7778,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R (R Z4841 u72 72) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,(R Z5644 u124 124),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,(R Z3994 u72 72),Z308,Z308⟩,⟨Z1403,(R (R Z4954 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2146,Z5974,Z2146,Z2146⟩,⟨Z2952,Z7011,Z2952,Z2952⟩⟩,⟨⟨Z556,Z4236,Z556,Z556⟩,⟨(R u93 Z1536 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2303 45),Z6192,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7540,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z982,Z4668,Z982,Z982⟩,⟨Z1801,Z5297,Z1801,Z1801⟩,⟨(R u49 Z2505 49),Z6520,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1278,(R Z4863 u72 72),Z1278,Z1278⟩,⟨Z1969,(R Z5740 u124 124),Z1969,Z1969⟩,⟨Z2768,Z6807,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4064 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1426,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1426,Z1426⟩,⟨Z2184,Z6010,Z2184,Z2184⟩,⟨(R Z2994 u124 124),Z7096,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4364,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1590 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),Z6280,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3293 128),Z7689,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1827,(R Z5465 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1099 24),(R Z4777 u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1853,Z5540,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6614,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R (R Z4907 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2035,(R Z5799 u124 124),Z2035,Z2035⟩,⟨(R u120 Z2817 120),Z6850,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z465,(R (R Z4103 u12 12) u76 76),Z465,Z465⟩,⟨(R u93 Z1489 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨Z3045,Z7245,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4524 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5190 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z6392,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z7733,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4818 u72 72) u103 103),Z1148,Z1148⟩,⟨Z1869,(R Z5590 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1370,(R (R Z4926 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R Z5866 u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6964,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z510,(R Z4180 u124 124),Z510,Z510⟩,⟨(R u29 Z1506 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2259,Z6136,Z2259,Z2259⟩,⟨(R Z3073 u64 64),Z7513,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z926,Z4620,Z926,Z926⟩,⟨Z1762,(R Z5250 u103 103),Z1762,Z1762⟩,⟨(R u80 Z2479 80),Z6434,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3417,Z7800,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨(R u24 Z1203 24),(R Z4847 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1945 u46 46),(R Z5660 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2731,Z6741,Z2731,Z2731⟩⟩,⟨⟨Z320,(R Z4016 u72 72),Z320,Z320⟩,⟨Z1408,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1408,Z1408⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨Z2964,Z7027,Z2964,Z2964⟩⟩,⟨⟨(R Z560 u76 76),Z4251,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3195 128),Z7544,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4723 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5310 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z4870 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R Z5751 u124 124),Z1973,Z1973⟩,⟨(R u120 Z2772 120),Z6812,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4075 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4976 u12 12) u76 76) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2188,Z6018,Z2188,Z2188⟩,⟨(R Z2998 u124 124),Z7119,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4386,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z6352,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3300 128),Z7699,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R (R Z4748 u12 12) u72 72) u76 76) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1831,Z5476,Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z4783 u72 72),Z1127,Z1127⟩,⟨Z1857,Z5552,Z1857,Z1857⟩,⟨(R u49 Z2586 49),Z6630,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1350,(R (R Z4912 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2043,(R (R Z5825 u103 103) u124 124),Z2043,Z2043⟩,⟨Z2831,Z6863,Z2831,Z2831⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4111 u12 12) u76 76) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,Z6084,Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z7312,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4556,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1734,Z5216,Z1734,Z1734⟩,⟨(R u109 Z2424 109),Z6410,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3341,Z7742,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,(R Z4825 u72 72),Z1164,Z1164⟩,⟨Z1894,(R Z5605 u124 124),Z1894,Z1894⟩,⟨(R Z2649 u56 56),Z6680,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨Z1388,(R (R Z4930 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z5954,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z6985,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4200,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1510 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2270,Z6148,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7517,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4628 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1783,Z5256,Z1783,Z1783⟩,⟨(R u49 Z2491 49),Z6496,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,Z7810,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1209 24),(R Z4852 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨Z2752,Z6795,Z2752,Z2752⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4040 u72 72) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1412,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1412,Z1412⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨Z2978,Z7057,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z6252,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3229,Z7580,Z3229,Z3229⟩⟩,⟨⟨(R u20 Z992 20),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3813,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1307,(R (R (R Z4880 u72 72) u103 103) u124 124),Z1307,Z1307⟩,⟨Z1983,(R Z5761 u103 103),Z1983,Z1983⟩,⟨(R u120 Z2776 120),Z6831,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4081 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4980 u12 12) u76 76),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2199,Z6036,Z2199,Z2199⟩,⟨Z3009,Z7124,Z3009,Z3009⟩⟩,⟨⟨(R Z747 u16 16),Z4402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1639 128),(R (R Z5056 u12 12) u76 76),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2365 109),Z6364,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7705,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z4754 u72 72),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1835,(R Z5486 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),(R (R Z4765 u72 72) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5521,Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3823,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,(R (R Z4895 u72 72) u124 124),Z1335,Z1335⟩,⟨Z1993,(R Z5771 u124 124),Z1993,Z1993⟩,⟨Z2787,Z6837,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4088 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2218,Z6058,Z2218,Z2218⟩,⟨Z3023,Z7145,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z758 80),Z4420,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1659,(R Z5099 u124 124),Z1659,Z1659⟩,⟨(R u45 Z2385 45),Z6376,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7712,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R Z4804 u72 72),Z1140,Z1140⟩,⟨Z1862,Z5567,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1357,(R (R (R Z4918 u12 12) u76 76) u124 124),Z1357,Z1357⟩,⟨(R Z2053 u56 56),(R Z5844 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6906,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z502,(R (R Z4119 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1498 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2243,Z6108,Z2243,Z2243⟩,⟨Z3060,Z7370,Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4587,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5230,Z1750,Z1750⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6420,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),(R Z4836 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,(R Z5631 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6704,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z298,(R (R (R Z3976 u12 12) u72 72) u76 76),Z298,Z298⟩,⟨Z1400,(R (R Z4936 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2133,Z5964,Z2133,Z2133⟩,⟨Z2942,Z6990,Z2942,Z2942⟩⟩,⟨⟨Z551,(R Z4224 u103 103),Z551,Z551⟩,⟨(R u93 Z1533 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6160,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7534,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z979,(R Z4647 u103 103),Z979,Z979⟩,⟨Z1791,(R Z5290 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2498 49),Z6512,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u24 Z1225 24) u56 56),(R (R Z4860 u72 72) u103 103),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z1963,(R (R Z5729 u103 103) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2762 120),Z6800,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4055 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1420,(R (R Z4968 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2178,Z6004,Z2178,Z2178⟩,⟨Z2991,Z7086,Z2991,Z2991⟩⟩,⟨⟨Z671,(R Z4338 u103 103),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z6270,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3245 128),Z7612,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u20 Z997 20),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1824,(R Z5456 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z6550,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1083 93),(R Z4771 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5531,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R Z4903 u72 72),Z1342,Z1342⟩,⟨Z2030,(R Z5787 u124 124),Z2030,Z2030⟩,⟨Z2805,Z6842,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4096 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨Z3042,Z7156,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z807 80),(R Z4484 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5149 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2396 45),Z6384,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3326,Z7725,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z35,Z35⟩,⟨(R Z1145 u88 88),(R Z4814 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,Z5579,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6658,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z1363,(R (R Z4923 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u120 Z2070 120),(R Z5854 u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2878 120),Z6951,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4136,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2253,Z6128,Z2253,Z2253⟩,⟨Z3067,Z7494,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4612 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R Z5239 u103 103),Z1759,Z1759⟩,⟨(R u80 Z2474 80),Z6428,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3395,Z7780,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z4842 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5645,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6724,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,(R Z3996 u72 72),Z309,Z309⟩,⟨Z1404,(R (R Z4955 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2150,Z5976,Z2150,Z2150⟩,⟨Z2958,Z7020,Z2958,Z2958⟩⟩,⟨⟨Z557,(R Z4243 u124 124),Z557,Z557⟩,⟨Z1552,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1552,Z1552⟩,⟨(R (R u45 Z2312 45) u46 46),Z6204,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3180 u64 64),Z7541,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4687,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,Z5298,Z1811,Z1811⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R (R Z4865 u72 72) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1970,Z5742,Z1970,Z1970⟩,⟨Z2769,Z6808,Z2769,Z2769⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4067 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u20 Z1428 20),(R (R Z4972 u12 12) u76 76),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2185,Z6012,Z2185,Z2185⟩,⟨(R Z2995 u124 124),Z7099,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4368,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3294 128),Z7695,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1828,(R Z5470 u124 124),Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),(R Z4779 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1854,(R Z5543 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6616,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z4908 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2037,(R Z5818 u103 103),Z2037,Z2037⟩,⟨(R u120 Z2820 120),Z6854,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z466,(R (R Z4104 u12 12) u76 76),Z466,Z466⟩,⟨(R u93 Z1490 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z7275,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4527,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2412 109),Z6396,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,Z7734,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),(R Z4821 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1870,Z5599,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨Z1376,(R (R Z4927 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u45 Z2090 45),(R Z5867 u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2895 49),Z6982,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),Z4184,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2264 u12 12),Z6138,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3075 u64 64),Z7514,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z927,(R Z4623 u103 103),Z927,Z927⟩,⟨Z1763,Z5251,Z1763,Z1763⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6436,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3420,Z7801,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u24 Z1204 24),(R Z4848 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1946 u46 46),Z5662,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2734,Z6761,Z2734,Z2734⟩⟩,⟨⟨Z323,(R (R Z4020 u72 72) u103 103),Z323,Z323⟩,⟨Z1409,(R (R Z4959 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2157 u46 46),Z5988,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2965,Z7029,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4252,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7546,Z3209,Z3209⟩⟩,⟨⟨Z988,(R Z4724 u124 124),Z988,Z988⟩,⟨Z1815,(R Z5311 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R (R Z4873 u72 72) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,(R Z5753 u103 103),Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z6815,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4078 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4977 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨Z2999,Z7120,Z2999,Z2999⟩⟩,⟨⟨Z714,Z4388,Z714,Z714⟩,⟨(R u93 Z1595 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2362 109),Z6358,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7701,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1832,(R Z5478 u124 124),Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6574,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z4799 u72 72),Z1128,Z1128⟩,⟨Z1858,Z5558,Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6632,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z3863,Z255,Z255⟩,⟨Z1353,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1353,Z1353⟩,⟨Z2045,(R Z5827 u103 103),Z2045,Z2045⟩,⟨(R Z2839 u103 103),Z6876,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4112 u12 12) u76 76) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨(R Z3050 u124 124),Z7344,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4559 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1735,Z5222,Z1735,Z1735⟩,⟨Z2435,Z6412,Z2435,Z2435⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z4827 u72 72),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2660 120),Z6682,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1391,(R (R Z4931 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 Z2116 109),Z5956,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),Z6986,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4204,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2273,Z6150,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7518,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4639 u103 103) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1786,Z5257,Z1786,Z1786⟩,⟨(R u49 Z2492 49),Z6500,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3428,Z7825,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4854 u72 72),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1956,(R Z5699 u124 124),Z1956,Z1956⟩,⟨Z2754,Z6796,Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4048 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1413,(R (R Z4964 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2165,Z5996,Z2165,Z2165⟩,⟨Z2979,Z7059,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4320,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7582,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1820,(R Z5423 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z6543,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3816,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1323,(R (R Z4881 u72 72) u103 103),Z1323,Z1323⟩,⟨Z1984,(R Z5762 u103 103),Z1984,Z1984⟩,⟨Z2777,Z6832,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4083 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2205,Z6046,Z2205,Z2205⟩,⟨Z3011,Z7125,Z3011,Z3011⟩⟩,⟨⟨(R Z748 u16 16),(R Z4412 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5061,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2381,Z6366,Z2381,Z2381⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7706,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4756 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1836,(R Z5506 u124 124),Z1836,Z1836⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),(R Z4766 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5524 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6602,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3824,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1336,(R Z4897 u72 72),Z1336,Z1336⟩,⟨Z1996,Z5772,Z1996,Z1996⟩,⟨Z2801,Z6839,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2219,Z6060,Z2219,Z2219⟩,⟨Z3037,Z7146,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z759 80),Z4427,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5101,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,Z7714,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R (R Z4810 u72 72) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z5571,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3875,Z265,Z265⟩,⟨Z1358,(R (R Z4919 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2056 u56 56),Z5845,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2872 120),Z6925,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z503,(R (R Z4120 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1499 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2247,Z6114,Z2247,Z2247⟩,⟨Z3061,Z7390,Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4591 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5232 u124 124),Z1751,Z1751⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6422,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z4839 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1930,Z5633,Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3984 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1401,(R (R Z4952 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨Z2946,Z7004,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4228,Z554,Z554⟩,⟨(R u93 Z1534 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6164,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3158,Z7535,Z3158,Z3158⟩⟩,⟨⟨Z980,(R Z4648 u103 103),Z980,Z980⟩,⟨Z1799,(R Z5291 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2499 49),Z6514,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z4861 u72 72),Z1254,Z1254⟩,⟨Z1967,(R Z5735 u124 124),Z1967,Z1967⟩,⟨(R u120 Z2763 120),Z6802,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z354,(R (R Z4062 u12 12) u76 76),Z354,Z354⟩,⟨(R u20 Z1422 20),(R (R Z4969 u12 12) u76 76),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2182,Z6006,Z2182,Z2182⟩,⟨Z2992,Z7087,Z2992,Z2992⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4340 u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1582 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z6272,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z7625,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z998 20),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1825,Z5459,Z1825,Z1825⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,(R Z4772 u72 72),Z1091,Z1091⟩,⟨Z1851,Z5537,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6610,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z4904 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2032,(R Z5790 u103 103),Z2032,Z2032⟩,⟨Z2807,Z6848,Z2807,Z2807⟩⟩,⟨⟨Z455,(R (R Z4099 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2225,Z6068,Z2225,Z2225⟩,⟨Z3043,Z7165,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z813 80),Z4519,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5170 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2397 45),Z6386,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3328,Z7727,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z4815 u72 72),Z1146,Z1146⟩,⟨Z1867,(R Z5585 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1368,(R (R Z4924 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5855,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6955,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4156,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2254,Z6130,Z2254,Z2254⟩,⟨Z3068,Z7495,Z3068,Z3068⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨Z1760,Z5246,Z1760,Z1760⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6430,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3399,Z7789,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z4844 u72 72),Z1200,Z1200⟩,⟨Z1940,(R Z5655 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6737,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z310,(R Z4000 u72 72),Z310,Z310⟩,⟨Z1406,(R (R Z4956 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨Z2959,Z7024,Z2959,Z2959⟩⟩,⟨⟨Z558,(R Z4244 u124 124),Z558,Z558⟩,⟨Z1553,(R (R Z5027 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6208,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7542,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4706,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),Z5302,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z4866 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨Z2770,Z6810,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4070 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u20 Z1431 20),(R (R Z4973 u12 12) u76 76),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨(R Z2996 u124 124),Z7100,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4370,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6288,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7697,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1829,(R Z5473 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2525 49),Z6564,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),(R (R Z4781 u72 72) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1855,Z5544,Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z6620,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,(R (R Z4910 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2039,(R Z5822 u103 103),Z2039,Z2039⟩,⟨(R u120 Z2822 120),Z6856,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z476,(R (R (R Z4109 u12 12) u76 76) u124 124),Z476,Z476⟩,⟨(R u93 Z1491 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,⟨(R Z3047 u124 124),Z7280,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4543 u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u109 Z2420 109),Z6406,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),(R (R Z4823 u72 72) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,(R Z5600 u103 103),Z1871,Z1871⟩,⟨Z2626,Z6674,Z2626,Z2626⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1380,(R (R Z4928 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2107,Z5875,Z2107,Z2107⟩,⟨(R u49 Z2901 49),Z6983,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R u29 Z1508 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2266 u12 12),Z6140,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3078 u64 64),Z7515,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z929,(R Z4624 u103 103),Z929,Z929⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6440,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3422,Z7805,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4850 u72 72),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z1948 u46 46),(R (R Z5684 u103 103) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2742,Z6768,Z2742,Z2742⟩⟩,⟨⟨Z340,(R Z4024 u72 72),Z340,Z340⟩,⟨Z1410,(R (R Z4960 u12 12) u76 76),Z1410,Z1410⟩,⟨(R Z2158 u46 46),Z5990,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2967,Z7034,Z2967,Z2967⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u29 Z1557 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7557,Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4732,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1817 u103 103),Z5312,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R Z4875 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z5754,Z1975,Z1975⟩,⟨(R u120 Z2774 120),Z6829,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4079 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4978 u12 12) u76 76),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2197,Z6024,Z2197,Z2197⟩,⟨Z3005,Z7121,Z3005,Z3005⟩⟩,⟨⟨Z722,(R Z4390 u103 103),Z722,Z722⟩,⟨Z1606,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6360,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7702,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1833,Z5479,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6576,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,(R Z4801 u72 72),Z1131,Z1131⟩,⟨Z1859,(R Z5559 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6634,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨Z1354,(R (R Z4914 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2048,(R (R Z5829 u103 103) u124 124),Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6890,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z491,(R (R Z4114 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1495 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,Z6088,Z2240,Z2240⟩,⟨Z3054,Z7346,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5223,Z1736,Z1736⟩,⟨(R (R Z2456 u46 46) u64 64),Z6414,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R (R Z4830 u72 72) u103 103),Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2666 120),Z6684,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3946,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R (R Z4932 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6987,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4208,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,Z6152,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7519,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4640 u103 103) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1787,(R Z5274 u124 124),Z1787,Z1787⟩,⟨(R u49 Z2495 49),Z6504,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z4856 u72 72) u124 124),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R Z2755 u56 56),Z6797,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4050 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1414,(R (R Z4965 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2174,Z5998,Z2174,Z2174⟩,⟨Z2982,Z7061,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4333,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2321 109),Z6260,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),Z7585,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6544,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3818,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1327,(R (R Z4882 u72 72) u103 103),Z1327,Z1327⟩,⟨Z1987,(R (R Z5765 u103 103) u124 124),Z1987,Z1987⟩,⟨Z2779,Z6833,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4084 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1471 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,Z6048,Z2209,Z2209⟩,⟨Z3016,Z7126,Z3016,Z3016⟩⟩,⟨⟨(R u80 Z755 80),Z4414,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1644 80),(R Z5070 u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1013 20),(R Z4758 u72 72),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1837,Z5508,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29311 ok29311)
