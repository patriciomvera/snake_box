import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 122058542669974) (lf 98965710602256) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114341567) (lf 123157382692916) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 8707800042780114944038) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 810731499300347928) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 91268592222216) (lf 128107132035271) (lf 128107132035271)) (lf 17047609578)) (node (node (lf 44531361898509) (lf 954857684640227372) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 810734797835321374) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 7674638246268285353998) (lf 14430150867) (lf 14430150867)) (lf 14093889002892771967038)) (node (node (lf 1237015) (lf 1008922871206674499) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7379508371979579588652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810645) (lf 129753513033766) (lf 1810645) (lf 1810645)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3211639) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 9371954874934276915216) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 129754184122416) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 810737553593761820) (lf 11476770955) (lf 11476770955)) (node (lf 1053936882281627786) (lf 7379472334386467536924) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 78074720927756) (lf 15772246155) (lf 15772246155)) (lf 7852433461)) (node (node (lf 114908697059465) (lf 864790095440904244) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446778294416) (lf 7896071241543333707806) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330671253) (lf 90169885884436) (lf 121510330671253) (lf 121510330671253)) (lf 70927023611969)) (node (node (lf 118209782161559) (lf 17047249022) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362510361) (lf 8265096202707324796972) (lf 4362510361) (lf 4362510361)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375)) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 117661971955796) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 134153707094086) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537246859) (lf 864780749256523806) (lf 10537246859) (lf 10537246859)) (node (lf 97318390292621) (lf 8264952078723155656732) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472298791052) (lf 9002749775282748817420) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 17114783987)) (node (node (lf 14161191059) (lf 900827140072210486) (lf 14161191059) (lf 14161191059)) (node (lf 7852171315) (lf 819747494782418984) (lf 7852171315) (lf 7852171315)) (node (lf 118211661586583) (lf 91269531746326) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 1677910037) (lf 85771570872336) (lf 1677910037) (lf 1677910037)) (node (lf 104466222563498) (lf 1144014369366392878) (lf 104466222563498) (lf 104466222563498)) (node (lf 1153045214564942032) (lf 1949806) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 864770297789153296) (lf 13355901063) (lf 13355901063)) (node (lf 2751782921) (lf 8264961083723387158552) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 91268592222216) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742765)) (node (node (lf 25840603766799) (lf 819747502097350696) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 9371900838335818137628) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879407022094) (lf 1163278) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 140753999134952)) (node (node (lf 86321931657349) (lf 12886237248) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 9371810772940340330536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810643) (lf 91270471270436) (lf 1810643) (lf 1810643)) (lf 3440925)) (node (node (lf 103914386137229) (lf 6641602564839673528336) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 17046683694) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 9002803831672416895012) (lf 1925283) (lf 1925283)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 7896071254737473241142) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 900809545872900120) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289417) (lf 6715326497336932417564) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 96766150443016) (lf 114912455598217) (lf 114912455598217)) (lf 13651122103080490516530)) (node (node (lf 26939175837705) (lf 98966985670702) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605737) (lf 1008893184392413214) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 9076590795872761413646) (lf 14430134419) (lf 14430134419)) (lf 141304358953151)) (node (node (lf 30238650327059) (lf 1144030862041055299) (lf 30238650327059) (lf 30238650327059)) (node (lf 855784546461073558) (lf 9371756731943835041836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 108863462883376) (lf 6510338135) (lf 6510338135)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 7084252369413516525592) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 140749300564016) (lf 16577847527) (lf 16577847527))) (node (node (lf 909820592747806859) (lf 954852741669879836) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59926403964965) (lf 9371720694350722990108) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624713357) (lf 81373255860236) (lf 13624713357) (lf 13624713357)) (lf 16443547861)) (node (node (lf 114910844559501) (lf 954862087988478004) (lf 114910844559501) (lf 114910844559501)) (node (lf 7717969971) (lf 7896107270340352737310) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364884) (lf 1212436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304358772929)) (node (node (lf 100615985488007) (lf 6641512492847125954576) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271735889944) (lf 117659287601196) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 1843297) (lf 127556637229126) (lf 1843297) (lf 1843297)) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 819747502366670982) (lf 7822194189957278826520) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 135253889826896) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731940485) (lf 963857187447791646) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 7822239228152575868956) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747531) (lf 8781587004781436207116) (lf 7449747531) (lf 7449747531)) (lf 17114783959)) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 1144006672784932904) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568553951430) (lf 130851950936086) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 84122774184073) (lf 6641539514444890226704) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 12885426222) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 129757942218856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 1008885487811190800) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 8265006119719660945432) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 114358336749576) (lf 40136939708425) (lf 40136939708425)) (lf 15906676909)) (node (node (lf 3154370575) (lf 954870334661230632) (lf 3154370575) (lf 3154370575)) (node (lf 61026049810471) (lf 123155772080156) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 134149948997646) (lf 5436416017) (lf 5436416017)) (lf 17181868264)) (node (node (lf 117108257235077) (lf 1144019866924638272) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 114360215797796) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 120958896808076) (lf 94567664025616) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592311) (lf 9371765743541136310324) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 7896107283534492270646) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986815079) (lf 9076870032243798425638) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915957384) (lf 756690502392545308) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 936859236700815496) (lf 114358336749576) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577880275)) (node (node (lf 10035244958226898321416) (lf 123158389325870) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766697) (lf 8264952079822667284510) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 8707800029585975410702) (lf 64327135043605) (lf 64327135043605)) (lf 1153061708850118878)) (node (node (lf 87421443301523) (lf 1144031961552699459) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974220062870) (lf 100067101294636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 129754184122416) (lf 778327) (lf 778327)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 711652307095502872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9371909865326282195008) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 127556503011396) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 963856087935991836) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611409) (lf 96766418878476) (lf 15906611409) (lf 15906611409)) (lf 1103514964915290292)) (node (node (lf 936845489248256140) (lf 1008905279020490804) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 6125057704176870785044) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 954862082686615598) (lf 417835) (lf 417835)) (node (lf 12987084341976450695248) (lf 1704016) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473723))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9371720692151699734552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839052807) (lf 76974940848136) (lf 5839052807) (lf 5839052807)) (node (lf 7315742795) (lf 134156257230956) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 13087522846) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 105563585773596) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747471) (lf 9445804899425009385484) (lf 7449747471) (lf 7449747471)) (lf 16577650871)) (node (node (lf 46732801187861) (lf 1144021519950659638) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7822239234749645635624) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 96767089967126) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3457297)) (node (node (lf 84122707067016) (lf 9371657637358869921808) (lf 84122707067016) (lf 84122707067016)) (node (lf 499765) (lf 1008922871206674478) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 140753327095916) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 9664225296) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670217) (lf 109961363914776) (lf 3288670217) (lf 3288670217)) (node (lf 57729796874309) (lf 140746616209416) (lf 57729796874309) (lf 57729796874309)) (lf 69826438324271)) (node (node (lf 711647915559436422) (lf 13087604776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122169894) (lf 6715371534432717832222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 7305649321597894688782) (lf 15101206729) (lf 15101206729)) (lf 1711438234930348092)) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 819749693805674540) (lf 4228309031) (lf 4228309031)) (node (lf 794717) (lf 130852890460196) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 1288081172555022350) (lf 954842291477266448) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309039) (lf 9371810779537410097204) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 140748495257636) (lf 7852630117) (lf 7852630117)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 116557896908816) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 9371900852629469298742) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 108863462883376) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 756694358065217564) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8264898035527627112476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 130851011411976) (lf 1663051) (lf 1663051)) (lf 2007157)) (node (node (lf 10035389090457605734408) (lf 139646432993326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944616) (lf 7822239229252087496734) (lf 105564995944616) (lf 105564995944616)) (node (lf 102762974726246480931749908) (lf 140747018862606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1148553160883421374)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362526761) (lf 8265006130714777223212) (lf 4362526761) (lf 4362526761)) (node (lf 778271) (lf 140749300564016) (lf 778271) (lf 778271)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 9371657641756916432920) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 116561655005256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282128667113555558440) (lf 114362497499206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321394720907) (lf 1144021518205829148) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421184014633310388236) (lf 6715425576528734748700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906414733) (lf 129751768203276) (lf 15906414733) (lf 15906414733)) (lf 69826975031351)) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 108861583835156) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 6641530507245635469328) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 954863182198259758) (lf 1548459) (lf 1548459)) (node (lf 141302345474257) (lf 134154378182736) (lf 141302345474257) (lf 141302345474257)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 810737552788455440) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 78074452492296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943819) (lf 140753863966836) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 92362064068643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 109961632350236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449665551) (lf 90169483231246) (lf 7449665551) (lf 7449665551)) (lf 17249001717)) (node (node (lf 117108257235091) (lf 954868679756505152) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 7822284270745919422504) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 129752439291926) (lf 778323) (lf 778323)) (lf 3277077)) (node (node (lf 1279055281468375052) (lf 7084306408210998558736) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953559221) (lf 14362001454) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 8707610890496253411364) (lf 1892547) (lf 1892547)) (lf 3375445))) (node (node (node (lf 110511187370119) (lf 1144021517400522768) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101424440460528091144) (lf 8707601867903835865096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 8523735087)) (node (node (lf 86871016292486) (lf 94568939110444) (lf 86871016292486) (lf 86871016292486)) (node (lf 91277957943849737030778894) (lf 6641602572536254922782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329702032) (lf 9002749776382260445198) (lf 123159329702032) (lf 123159329702032)) (lf 70927023792239)) (node (node (lf 7822230220957885309074) (lf 1144024267454660680) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7986405399) (lf 11543101484) (lf 7986405399) (lf 7986405399)) (node (lf 761885) (lf 108862791794726) (lf 761885) (lf 761885)) (lf 3227941)) (node (node (lf 105014031999119) (lf 6715425569931664982032) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 9371900851529957670964) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 9445525690541763067942) (lf 15906709733) (lf 15906709733)) (lf 3440993))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (node (lf 122058542669966) (lf 9371756716550672252944) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 810737553325326360) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 6198817663272125448220) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 8560036922513145774088) (lf 114912455614601) (lf 114912455614601)) (lf 17047609574)) (node (node (lf 26939175854089) (lf 1008900880973979692) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622121) (lf 864777994169073694) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309199059) (lf 96766553096206) (lf 16309199059) (lf 16309199059)) (lf 14093884494345342271550)) (node (node (lf 30238650343447) (lf 1008922877850550356) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 7822230229749414133804) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 130853024677926) (lf 14832803997) (lf 14832803997)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 139647641436176) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 130853695766576) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 14027415749) (lf 7674485122781442850828) (lf 14027415749) (lf 14027415749)) (lf 13724904574675183108148)) (node (node (lf 114910844559503) (lf 864790088998453300) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 91269397528596) (lf 134704470204565) (lf 134704470204565)) (lf 8657838145)) (node (node (lf 100615985488019) (lf 5756068777307456864272) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557105689) (lf 116559775957036) (lf 3557105689) (lf 3557105689)) (node (lf 17114587351) (lf 140750642741316) (lf 17114587351) (lf 17114587351)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 9371702677753190219800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369674949) (lf 9371909876321398472788) (lf 15369674949) (lf 15369674949)) (node (lf 15638257833) (lf 140750776959046) (lf 15638257833) (lf 15638257833))) (node (node (lf 11610988683) (lf 864777994370547742) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577771) (lf 98966515908636) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970471896088716) (lf 7674593209172499939340) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16577880279)) (node (node (lf 12013723795) (lf 954863182198366262) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 864783491727212584) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 108861718052886) (lf 135804116164759) (lf 135804116164759)) (lf 3383707)) (node (node (lf 1677910025) (lf 9371648630159615164432) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 954868679756480558) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 1998964) (lf 140752589668560) (lf 140752589668560)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 954842291477438480) (lf 13356032135) (lf 13356032135)) (node (lf 7046766631) (lf 100065759117336) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 96766150443016) (lf 1646665) (lf 1646665)) (lf 7315693613)) (node (node (lf 2080514063) (lf 878301994170105896) (lf 2080514063) (lf 2080514063)) (node (lf 26941189316623) (lf 8265105201110486532124) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879004368910) (lf 127552879132686) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17181884660)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 109962437656616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 96768029491236) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 103364630315148) (lf 6715389541134645952528) (lf 103364630315148) (lf 103364630315148)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 107763145932836) (lf 1990851) (lf 1990851)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 9371765723749927010320) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 140748629475366) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 954852741401444376) (lf 110512261243017) (lf 110512261243017)) (node (lf 792726454291169416) (lf 7084261378811794538524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595131529) (lf 8560081958509419560968) (lf 128106595131529) (lf 128106595131529)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 105564055535662) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 10603577374) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309182611) (lf 107761669537806) (lf 16309182611) (lf 16309182611)) (lf 141304358887615)) (node (node (lf 47830836371475) (lf 14362632278) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 114361021104176) (lf 794719) (lf 794719)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 7379400274593406222360) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9371900858127027437632) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9445804919216218685488) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 819740897712652316) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832771269) (lf 82472767504396) (lf 14832771269) (lf 14832771269)) (lf 16443547829)) (node (node (lf 114910844559497) (lf 954862082686738484) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031301390908245950482) (lf 109961766567966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098995421161226388) (lf 130851816718356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248821441)) (node (node (lf 118208171532423) (lf 6715299469142098378768) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271601672216) (lf 123156845821996) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 12987084341976450695248) (lf 129755660517446) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 734170311808974864) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981128999074) (lf 7895981166252251250712) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5839069255) (lf 9371954913417183887446) (lf 5839069255) (lf 5839069255)) (node (lf 1049465172316979368) (lf 140751448047696) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293082253) (lf 1008893184392585246) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 8264961085922410414108) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436432399) (lf 129751768203276) (lf 5436432399) (lf 5436432399)) (lf 17114783927)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852171285) (lf 8264952085320225423400) (lf 7852171285) (lf 7852171285)) (node (lf 999917328870719638) (lf 90170020102166) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293453)) (node (node (lf 84122707067016) (lf 7084261372214724771856) (lf 84122707067016) (lf 84122707067016)) (node (lf 532541) (lf 1144019866924613678) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 140753058660456) (lf 1892581) (lf 1892581)) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 40133852274697) (lf 40133852274697)) (node (lf 2751766537) (lf 105563317338136) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874311) (lf 1114120) (lf 57729796874311) (lf 57729796874311)) (lf 130307833233580)) (node (node (lf 87420906365067) (lf 963877533915988008) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 9371954881531346681884) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223377) (lf 135249460641806) (lf 6510223377) (lf 6510223377)) (lf 8658002029)) (node (node (lf 117110136316053) (lf 1144021520621748288) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405351) (lf 123156577386536) (lf 3691405351) (lf 3691405351)) (node (lf 122060556353738) (lf 1343524) (lf 122060556353738) (lf 122060556353738)) (lf 3408159)) (node (node (lf 990895282651824268) (lf 9371720687753653223440) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592303) (lf 7822284277342989189172) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 130852890460196) (lf 7315726437) (lf 7315726437)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 141300197728433) (lf 109963377180726) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274567) (lf 9445840942515679576102) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 1144003925751349272) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044931881915941000) (lf 6715371533333206204444) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044945627757707400) (lf 8560226073697495678984) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 10035389073414974177288) (lf 1335342) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318390276241) (lf 98966650126366) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879364) (lf 127552879132686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153061708850118846)) (node (node (lf 100615582834835) (lf 15033172003) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362526773) (lf 7379562415175108132908) (lf 4362526773) (lf 4362526773)) (node (lf 8523604055) (lf 130853695766576) (lf 8523604055) (lf 8523604055)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 6641539518842936737816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734143692805) (lf 123158187999296) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 129755526299716) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 10469531676) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 1008892084880785436) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771213) (lf 108861046964236) (lf 14832771213) (lf 14832771213)) (lf 2023543)) (node (node (lf 936845489248256136) (lf 1008913530995081268) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388627) (lf 9371909846634584522782) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 9002758786880050085908) (lf 65426781003799) (lf 65426781003799)) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 9371630615761105649680) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371881738282) (lf 1008905279020367918) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585337444088922192) (lf 127557308317776) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 89619861717008) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 819738698689396760) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 140753327095916) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 1144003926154002462) (lf 10537246853) (lf 10537246853)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 82472901722126) (lf 7449698375) (lf 7449698375)) (lf 140204310421687)) (node (node (lf 83418980840614172431630340) (lf 900825489529700416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 7896026211044618059816) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 107762206408726) (lf 778333) (lf 778333)) (lf 3490065)) (node (node (lf 10268885128) (lf 6346436645261274316816) (lf 10268885128) (lf 10268885128)) (node (lf 4094009373) (lf 14227767342) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 140753461313646) (lf 1876131) (lf 1876131)) (lf 3490127))) (node (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046832169) (lf 116558433779736) (lf 7046832169) (lf 7046832169)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (lf 7449960495)) (node (node (lf 79174434898054) (lf 1144006675268616232) (lf 79174434898054) (lf 79174434898054)) (node (lf 91277957880799342247591950) (lf 7084306415907579953182) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399313) (lf 90169483231246) (lf 14027399313) (lf 14027399313)) (lf 1711438234393477180)) (node (node (lf 117110136283269) (lf 1008916280780783688) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309015) (lf 864785690750468140) (lf 4228309015) (lf 4228309015)) (node (lf 6510321693) (lf 134151425392676) (lf 6510321693) (lf 6510321693)) (lf 3522847)) (node (node (lf 1288081174635470870) (lf 1008885487811018768) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 9445804912619148918820) (lf 7315693605) (lf 7315693605)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 9371900831738748370960) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151792) (lf 117659958689846) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798663) (lf 8781541988576371720240) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 878294296783290396) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 92369446043676) (lf 11611234443) (lf 11611234443)) (node (lf 876619) (lf 134149546344456) (lf 876619) (lf 876619)) (lf 7852679253)) (node (node (lf 79724190736521) (lf 139651063988270) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318323159184) (lf 100066161770526) (lf 97318323159184) (lf 97318323159184)) (node (lf 134704470319301) (lf 9445795893325266255886) (lf 134704470319301) (lf 134704470319301)) (lf 2105473)) (node (node (lf 118208171548823) (lf 1144037461594194016) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362526745) (lf 105564659515436) (lf 4362526745) (lf 4362526745)) (node (lf 8523603999) (lf 108864805060676) (lf 8523603999) (lf 8523603999)) (lf 3506479))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 6346436649659320827928) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295834821) (lf 117661166649416) (lf 14295834821) (lf 14295834821)) (node (lf 13282128667113555558440) (lf 9002947965552190685254) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 89620801241118) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 7084360458003596869660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298791108) (lf 130851279847436) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 13798732086116386390102)) (node (node (lf 10109185075051545919507) (lf 13087703092) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1482805) (lf 774711497971826728) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 130851816718356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 6715317483540607893520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 963870381587218478) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 140751448047696) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 810727102260609040) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 81372987424776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943787) (lf 9445804952201567518828) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 107213658374184) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 9371846795140289593372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054918) (lf 91268994875406) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577896681)) (node (node (lf 99516339626131) (lf 1008911880586788928) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 7896071247040891846696) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 130851950936086) (lf 680011) (lf 680011)) (lf 3424537)) (node (node (lf 1279072875734867988) (lf 92368640737296) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559213) (lf 1144031961552699438) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 9445480653445977653284) (lf 1892515) (lf 1892515)) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 734172511369134104) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 9371909843336049639448) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 9445471630853560107016) (lf 114912455614661) (lf 114912455614661)) (lf 139654017663206)) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7084324430306089467934) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9445471634152094990350) (lf 1728595) (lf 1728595)) (lf 14093889002893308969054)) (node (node (lf 7822230218758660702340) (lf 1144024264971190339) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 1144008871808188460) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 114360350015526) (lf 15101305045) (lf 15101305045)) (lf 3260709)) (node (node (lf 122606218043535) (lf 7084360451406527102992) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8265105214304626065460) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3473761))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552427150) (lf 7822239221555506102288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 819744752580083736) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 711654506118758428) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 8707610875103090622472) (lf 128106595147913) (lf 128106595147913)) (lf 7986913395)) (node (node (lf 44531361898505) (lf 11544059948) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189333009) (lf 954849988058660894) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916691) (lf 8560081961807954444302) (lf 14295916691) (lf 14295916691)) (lf 141304358953199)) (node (node (lf 47830836387863) (lf 14227767363) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810589) (lf 134151559610406) (lf 1810589) (lf 1810589)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3277175) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 702645107840745496) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 134152230699056) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513099) (lf 78074720927756) (lf 15906513099) (lf 15906513099)) (lf 16443662549)) (node (node (lf 97316510998665) (lf 900827139937992756) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 96766955749396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249067233)) (node (node (lf 118208171532435) (lf 5829855753602429288464) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362412057) (lf 9371900847131911159852) (lf 4362412057) (lf 4362412057)) (node (lf 14967038111) (lf 114362497499206) (lf 14967038111) (lf 14967038111)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 6641602569237720039448) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295801989) (lf 123159530176596) (lf 14295801989) (lf 14295801989)) (node (lf 15638241481) (lf 127557308317776) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720901) (lf 900827138461597726) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 9371756723147742019612) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298741900) (lf 9002803818478277361676) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16577880247)) (node (node (lf 14161207443) (lf 954870335600754742) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 1008898681950552104) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 114359276273686) (lf 135804653068487) (lf 135804653068487)) (lf 3358987)) (node (node (lf 1677893641) (lf 6198817656675055681552) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 963875879145439278) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652176) (lf 2015350) (lf 140752589652176) (lf 140752589652176)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 963859940119330832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9371765728147973521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 107761266884616) (lf 44535120453701) (lf 44535120453701)) (lf 1639370194860933164)) (node (node (lf 3154255887) (lf 864783498371137576) (lf 3154255887) (lf 3154255887)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 129751902421006) (lf 1712209) (lf 1712209)) (lf 16510779624)) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 116559507521576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 107763145932836) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 120956816359564) (lf 7084324422609508073488) (lf 120956816359564) (lf 120956816359564)) (node (lf 864795044384964764) (lf 8264961099116549947444) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990819) (lf 108862657576996) (lf 1990819) (lf 1990819)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 8657575985) (lf 105565330604086) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 8781695105466144456742) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 10939990040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957412) (lf 8264852999531353325596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 107761266884616) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547)) (node (node (lf 44533509398541) (lf 109964249595950) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 1144001175226794014) (lf 35737416605713) (lf 35737416605713)) (node (lf 8929188018558074372242) (lf 108861181181966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310388959)) (node (node (lf 30238650327047) (lf 14362001475) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107989974220161174) (lf 7896026213243641315372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 1441840) (lf 8523620447) (lf 8523620447)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 8264843990133075312664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 108864805060676) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 1008892084880957468) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 900805692213280796) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513093) (lf 90169349013516) (lf 15906513093) (lf 15906513093)) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 963869282075697204) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 116558836432926) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 134150351650836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304291655872)) (node (node (lf 118209782210711) (lf 7822104113566684741648) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 9371954890327439704108) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 134153707094086) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 711647910458277904) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 8264916047727113371672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 139652339056726) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 8781713142954398154832) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 10940039198) (lf 10537279629) (lf 10537279629)) (node (lf 130304812916909) (lf 100066027552796) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747527) (lf 130851279847436) (lf 7449747527) (lf 7449747527)) (lf 16577781975)) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 91269531746326) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375377)) (node (node (lf 84122707067016) (lf 7822131135164449013776) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074925) (lf 1008916274136809518) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 134156257230956) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 9663963152) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766629) (lf 9371810764144247308312) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453641) (lf 127552476479496) (lf 44535120453641) (lf 44535120453641)) (lf 1957999)) (node (node (lf 87420906365063) (lf 1008913530189774888) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 140747018862606) (lf 53331750363153) (lf 53331750363153)) (lf 8657936445)) (node (node (lf 99516339626117) (lf 954873085252239432) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405335) (lf 9371954888128416448552) (lf 3691405335) (lf 3691405335)) (node (lf 1810525) (lf 127554355527716) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 1302559) (lf 819734300642885648) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 109960827043856) (lf 1466531) (lf 1466531)) (node (lf 106115624304816) (lf 8265096208204882935862) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 107763951239216) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 1143997876692082712) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 7084306414808068325404) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 127552476479496) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16309182643)) (node (node (lf 10035389090457605750796) (lf 548910) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 9371756724247253647390) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 130851414065166) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1153061708849987774)) (node (node (lf 118207768879251) (lf 15033720928) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421737) (lf 7822284272944942678060) (lf 3691421737) (lf 3691421737)) (node (lf 6376054815) (lf 134152230699056) (lf 6376054815) (lf 6376054815)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 7822131139562495524888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 9371954901322555981888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 134153572876356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 13087506460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90671650296583557193433100) (lf 10469359644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906513037) (lf 114358605185036) (lf 15906513037) (lf 15906513037)) (lf 69826975260759)) (node (node (lf 936845489248239752) (lf 12080021539) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 9076545763175022510100) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 7896026205551489900690) (lf 5829873768000938803216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 12080021550) (lf 1564861) (lf 1564861)) (node (lf 1585337444088905808) (lf 129756331606096) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 107212047761424) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1008889885857529880) (lf 26940786663461) (lf 26940786663461)) (node (lf 118210990497927) (lf 6051171642093026263048) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 135255903092846) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 1144001175226966046) (lf 11610988677) (lf 11610988677)) (node (lf 6936768500368374268044) (lf 7822320292945868685340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5033746447) (lf 6493929531958414721038) (lf 5033746447) (lf 5033746447)) (lf 140204310192311)) (node (node (lf 86321931657363) (lf 900827140743299136) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 8264961092519480180776) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 108861718052886) (lf 761939) (lf 761939)) (lf 3522833)) (node (node (lf 10268868744) (lf 756683905322778640) (lf 10268868744) (lf 10268868744)) (node (lf 499757) (lf 1144030862041055278) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 6494001601647080685604) (lf 1925351) (lf 1925351)) (lf 3539279))) (node (node (node (lf 110510650499207) (lf 1144003925214478352) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046766601) (lf 9371900836136794882072) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 6493992579054663139336) (lf 57729259970569) (lf 57729259970569)) (lf 8523735143)) (node (node (lf 86871083442314) (lf 1144021519011135528) (lf 86871083442314) (lf 86871083442314)) (node (lf 91277957943850287122169870) (lf 8264898036627138740254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 8560027918612425900046) (lf 15101206673) (lf 15101206673)) (lf 1711431637323710524)) (node (node (lf 6641530511650192507012) (lf 13422362691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691307031) (lf 954857684640055340) (lf 3691307031) (lf 3691307031)) (node (lf 761941) (lf 140748495257636) (lf 761941) (lf 761941)) (lf 3178789)) (node (node (lf 1288081174635470862) (lf 9664053264) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341879) (lf 109963242962996) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 96768163708966) (lf 7852564517) (lf 7852564517)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 117657408552976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922736) (lf 123157516910646) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986798631) (lf 9076734929752535203888) (lf 7986798631) (lf 7986798631))) (node (node (lf 9814001136676590682123) (lf 774708756574732316) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15772000427) (lf 774704900902060060) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 140746616209416) (lf 1925323) (lf 1925323)) (lf 7852679221)) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944592) (lf 9371765731446508404766) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 82473304375316) (lf 117112149942421) (lf 117112149942421)) (lf 8658083937)) (node (node (lf 100615582834823) (lf 17046986878) (lf 100615582834823) (lf 100615582834823)) (node (lf 3691323417) (lf 8265042159511796252716) (lf 3691323417) (lf 3691323417)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431)) (lf 3522863))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 756688303369289752) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369576645) (lf 123158724870216) (lf 15369576645) (lf 15369576645)) (node (lf 1621353597059530792) (lf 127556637229126) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9731940491) (lf 810737553727979550) (lf 9731940491) (lf 9731940491)) (node (lf 90673421238059478307602444) (lf 7379508363183486566428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280788394124) (lf 134149814779916) (lf 990906280788394124) (lf 990906280788394124)) (lf 13798732086116386390070)) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 7084324435803647606824) (lf 3557187621) (lf 3557187621)) (node (lf 12618104422856248573974) (lf 134150351650836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3482023)) (node (node (lf 1253401) (lf 7084252365015470014480) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1008906378532012078) (lf 1564843) (lf 1564843)) (node (lf 123709958095056) (lf 1900648) (lf 123709958095056) (lf 123709958095056)) (lf 3473729))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 13355835527) (lf 13355835527)) (node (lf 3288670247) (lf 98966247473176) (lf 3288670247) (lf 3288670247)) (node (lf 1035937878814244998) (lf 82472499068936) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1071986469458493610)) (node (node (lf 25839664226315) (lf 810740302842593320) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 96766553096206) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 17249001705)) (node (node (lf 117108525670547) (lf 1008911876090257472) (lf 117108525670547) (lf 117108525670547)) (node (lf 846776247694688404) (lf 8265006128515753967656) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1558297154291384394) (lf 134150485868566) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3375389)) (node (node (lf 1279072875734867980) (lf 9371702673355143708688) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559197) (lf 15033172014) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 96768029491236) (lf 1990891) (lf 1990891)) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 756694357796782104) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 123155503644696) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 6494001586253917896712) (lf 128106595147973) (lf 128106595147973)) (lf 139654017663206)) (node (node (lf 9346855575561) (lf 878301994438541356) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365801) (lf 8264916051025648255006) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 91268994875406) (lf 5839167571) (lf 5839167571)) (lf 14093889002893308969022)) (node (node (lf 7822230220957683957892) (lf 1144024269602144328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633258007) (lf 6715425585324827770924) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843421) (lf 1359910) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 104464276177038) (lf 7822230214356251344912) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 117659824472116) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3490145))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 7822284278442500816950) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 134151559610406) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 864780748853870616) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 6641539521041959993372) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 9445480638052814864392) (lf 128107132035269) (lf 128107132035269)) (lf 7852679219)) (node (node (lf 44533509398543) (lf 13087637548) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 963857187447619614) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309215443) (lf 8781442890692871716878) (lf 16309215443) (lf 16309215443)) (lf 141304358953183)) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 98967589650476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 140748629475366) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3342711) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 6641530511643681980440) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 8265096213702441074752) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 135251742343216) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 900827138327379996) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 94568469331996) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027415693) (lf 9445372553860781031436) (lf 14027415693) (lf 14027415693)) (lf 16443662517)) (node (node (lf 114908697043081) (lf 954862082686615587) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691405331) (lf 9371810767442782191646) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 107762072190996) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249067201)) (node (node (lf 118209782145171) (lf 684626311284719632) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405152774043533336) (lf 8265105209906579554348) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 17114587295) (lf 1622086) (lf 17114587295) (lf 17114587295)) (lf 3178809))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 6715389545532692463640) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 139652204838996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 130855843250256) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 954849988058832926) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 7084369465202851627036) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436432455) (lf 108861046964236) (lf 5436432455) (lf 5436432455)) (lf 17114783975)) (node (node (lf 945853788350218387) (lf 1008913531129298998) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557072917) (lf 11274666024) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 1228822) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 1261021641035644936) (lf 711647909048991760) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 1008911876090232878) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 2097280) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 1122313) (lf 963849490866397200) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 7822284261949826400280) (lf 3288670245) (lf 3288670245)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061)) (node (node (lf 25840603750407) (lf 878307491728326696) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 9371909845535072895004) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 130851414065166) (lf 6510223433) (lf 6510223433)) (lf 17181884648)) (node (node (lf 99516071190661) (lf 1144019869408149568) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 9371900844932887904296) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827019) (lf 108862657576996) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 120958896808084) (lf 7822194185559232315408) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 7822284257551779889168) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 9371810780636921724982) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449944167) (lf 9445777892120896274470) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044928033423917192) (lf 86871887822876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249747652) (lf 108860778528776) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662515)) (node (node (lf 44533509398537) (lf 116553870237742) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416572945) (lf 7084360459103108497438) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 114358739402766) (lf 1744981) (lf 1744981)) (lf 140204310388927)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 127555160834096) (lf 6510338079) (lf 6510338079)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 85772107743256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 114362363281476) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 1008913529384468508) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 954848888547033116) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027366541) (lf 91268860657676) (lf 14027366541) (lf 14027366541)) (lf 134705544077493)) (node (node (lf 936828446616682632) (lf 1008905279020367907) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 9371900839435329765406) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 140747421515796) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162371)) (node (node (lf 118209782145159) (lf 8264825971336519286800) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 139649520484396) (lf 516139) (lf 516139)) (node (lf 1585337444088922204) (lf 140750776959046) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 94568200896536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912925767) (lf 139653010145376) (lf 6912925767) (lf 6912925767)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021453) (lf 10603749406) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577741) (lf 7822284264148849655836) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436399631) (lf 140746884644876) (lf 5436399631) (lf 5436399631)) (lf 16577781943)) (node (node (lf 46732801155093) (lf 1144014369366499382) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 7084369471799921393704) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 7674638250666331865110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408145)) (node (node (lf 10268885140) (lf 86871082516496) (lf 10268885140) (lf 10268885140)) (node (lf 4094074909) (lf 13422362670) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 135255768875116) (lf 1990885) (lf 1990885)) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 10939924496) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7822320290746845429784) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 130851011411976) (lf 57729259986953) (lf 57729259986953)) (lf 8523735147)) (node (node (lf 711647915559436422) (lf 11275624488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91276186993368266130636814) (lf 756691601904173086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791027728) (lf 6125057700878335901710) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1711438234930479164)) (node (node (lf 117108525670533) (lf 963880282359513160) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405427) (lf 139649252048936) (lf 7986405427) (lf 7986405427)) (node (lf 6510321749) (lf 129753378816036) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 1288063580368977934) (lf 864770297587679248) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 135250937036836) (lf 7047258149) (lf 7047258149)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8265096187314162008080) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 116560447045686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986864231) (lf 7674737344151785357360) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793767399556) (lf 878288799225069596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154485291) (lf 7822176177757792567324) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 129751499767816) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1108019665060905138)) (node (node (lf 10035389090457605750792) (lf 1597486) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 7379517371482252951582) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879316) (lf 135249460641806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153061708313116862)) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (node (lf 3691421721) (lf 7896071249239915102252) (lf 3691421721) (lf 3691421721)) (node (lf 1040479) (lf 135251742343216) (lf 1040479) (lf 1040479)) (lf 3408175))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 139650862661696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 140750642741316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9887652997286160605188) (lf 1144000075715338268) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 90673421238059478307651620) (lf 1144000075715166236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832672909) (lf 1146892) (lf 14832672909) (lf 14832672909)) (lf 69826975162455)) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 9371954882630858309662) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672326) (lf 96766955749396) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 702640709794234384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 864791188308672558) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 130855843250256) (lf 141302345490641) (lf 141302345490641)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 810727101253836816) (lf 13355786375) (lf 13355786375)) (node (lf 2751782949) (lf 10200924184) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 6493893499862860808200) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 140753461313646) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119757) (lf 774711505823563816) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488486564) (lf 8265042150715703230492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449698319) (lf 82472901722126) (lf 7449698319) (lf 7449698319)) (lf 9372058511608756486326)) (node (node (lf 99516071190675) (lf 954868679756480547) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 100066832859176) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 114359276273686) (lf 761931) (lf 761931)) (lf 3522835)) (node (node (lf 1286173) (lf 6641584550441164013584) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 1008923970718318638) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887)) (lf 3293521))) (node (node (node (lf 92919001325703) (lf 1143993478645571600) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 8265105198911463276568) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 90169080578056) (lf 57729796874249) (lf 57729796874249)) (lf 69826438291503)) (node (node (lf 86871083442310) (lf 94561087356963) (lf 86871083442310) (lf 86871083442310)) (node (lf 91277957943850287122137102) (lf 92369580261406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085524113) (lf 8781388847497343172622) (lf 123709085524113) (lf 123709085524113)) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 13423370312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7986405415) (lf 1008900880973807660) (lf 7986405415) (lf 7986405415)) (node (lf 6241820701) (lf 96768163708966) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 10551960982613777367054) (lf 1143993478645399568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 8560081975002093977638) (lf 6778560549) (lf 6778560549)) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3162487) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 123154966773776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441906352) (lf 9371954895824997842998) (lf 140750441906352) (lf 140750441906352)) (node (lf 6912794663) (lf 127555160834096) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 107212853067804) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 6641602571436743295004) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 9445777875628221857800) (lf 1663115) (lf 1663115)) (lf 7852564533)) (node (node (lf 97316511015049) (lf 878301994975412276) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995911824) (lf 7822284265248361283614) (lf 105564995911824) (lf 105564995911824)) (node (lf 134705007206597) (lf 82473304375316) (lf 134705007206597) (lf 134705007206597)) (lf 8658083905)) (node (node (lf 118207768879239) (lf 17046683715) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362510377) (lf 109962706092076) (lf 4362510377) (lf 4362510377)) (node (lf 17114603743) (lf 1605700) (lf 17114603743) (lf 17114603743)) (lf 3195187))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 8264898033328603856920) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 139651399532616) (lf 13490495621) (lf 13490495621)) (node (lf 1621353596925313064) (lf 130855172161606) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 95118293049483) (lf 878301993499017246) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292645) (lf 7822230220953321111580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963874826322060) (lf 140746884644876) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13798700558169410289718)) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 94569274638376) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038389123694614) (lf 140747421515796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3514795)) (node (node (lf 13745439023113) (lf 7822122127965194256400) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 12214255662) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 1933420) (lf 140752589668572) (lf 140752589668572)) (lf 3506497))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 9371756720948718764056) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466154191170060422) (lf 90169080578056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613)) (node (node (lf 25839664226311) (lf 878300894658461736) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488437388) (lf 116558702215196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054862) (lf 114358739402766) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17248985321)) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574692) (lf 105564391079976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 140747555733526) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 10478164998020038557708) (lf 774698303832293392) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058221) (lf 1144037459110920238) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 3539285))) (node (node (node (lf 92919001325701) (lf 774708756306296856) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 9371954879332323426328) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 7674593206973476683784) (lf 110514274869385) (lf 110514274869385)) (lf 16040935654)) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 94568603549726) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 8560036925811680657422) (lf 5839151123) (lf 5839151123)) (lf 14093889002893308837950)) (node (node (lf 7822230220957885309060) (lf 963886874261880899) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 7084360466799689891884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101304989) (lf 127554489745446) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 122056462221454) (lf 8264952072126085890064) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575583) (lf 9371909858729212428340) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 8560226090190170095654) (lf 15638241445) (lf 15638241445)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p35898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19240474fdd88561894242845c9dcb0844772452f8da20e3a295c52b0ac214ba7edc3db05a93f66368854e888f10a42234fd78b0607927eac5cd0cfd3f4e2b485670a913f461fe8389076e10527b2c2091ec93f3e32786649f9b12dc254856a9f9706840e94fc98d82179a7e3c47d0c95093e108824e903f20ac40f4fc5813e04740794f658c3a3d927e1c6530cfd3f063a9876a9f7f082430f82429f7b101c2d382009f77159c25d4ed38c523b4c36b4f5585ca09022a8c42b08fe3d522a7c54f0aca15427dcc04303953c460318f109f6f14042a64e9d88523a721c8c62f00ae117a1c7c38f07760e423d3c2070f4d3ed6005800703613ece00381b288b310ac22c4fb180ba11727d7c6c90d9606d21b3c22702e60d8e1b383b706c53eb62c683fb0dfe3eae74181f29f5315ec7d3c59d0b793b960318ee49043066c2d2854c900b13c47ca46bb8b921aec402882d10413e961e583d516fd2db6391871f16d93e8e2af8fa1880a1c520dcc1c51a5106d60dc80130369147e365851e9f3f3e7c13a826b1ad93e7e636826d18bd3e76107803d045d3e6e1f6858f1e693e6669481c11a8d3e5e09e81749f2b15ec2de4f93803203047524f9189e215f42624f8f906e1e4e40c87929f1b0a5c17a4f8b8c1608da28ec51d0ad53e2604f80d89f0f0ed47c2c5a104053e0e09e81b29d333a6417a421d840e00ac159821c9f0304f40bd4f7f82e20d827bec09f01e53dc676183c10d260ce20a2c1450ad505760ae8f709ef70844128c63104a13de639585c29eef03cc14d809f05b9171618880968b8717142af85c29eeb21243dac3b30f861ed27b9c8430f4b20a43d24f718b06079a7b7c5a10b793db628186969ed7027c0784f698e0a19ea7b3c2130536008a7b2c37704853d8e00a85e6903b205c40e4f61808605da7afc2110c5a179a7aec68310191f5e3f987d69eb7004c00c80f09eb3144c7abc8350fbb20a43ee4f558072111a418c0050eea20ac397473990621ce43fb85ae9ea70f2c3774435884210d27a8cf511ea635fc12a8d6c9ea709a412f8d609ea3358c6c7825b1aed3d3e103821c9e9b014c04740b7816e1d243bc468d8d1a15aa3d3c3470bde00b410f4781874e1e0441587a69e9704f40bb4f498402101c07b4f478b4e101c38b4e9f88063a7a79acf350b5d3d162c0843b09793d0e2d186d50e293d061f9818303e53cfe1fb80e903e93cf620086c11e771c9c38a4f2187d63c8279cc3cb0ae2162479bc5b11e6b103c3fe87ff0f7d3cce2cf87291e63100438b4f2f8a76107e39d876c883b30cc0bfc71f189d05e60bc800b02fd025e20f83b50839025604b80070129118603084609e5b16c4795c7011e5320f43fa475b90521d6a230c42b0a8e18bc230451f880a1c4a28dc51b0a3e15aa21bc2110c4e09fc12640038006000421b4f278b021302792c32d07153c8e021817a9e430f2c2074f1f8eee1ea278ec01903651eae40b87aa9e3714042b54f198c76203c3bbc82d0eed1f16240877f8c4a3c5a39bc7370efd10de2f6863b0f8a10da76fc0a701e11da676f876888b710ac22d4f1788561172788c42b1e211d063b985b10e822002781cf030ed13a5e26e873d0edd1f4674b87d09e2b194c33d4f1384a218b431887189e2318cc22e4f0f8c62093a786c21104a13c2e09e81b09e1313c42de4f078afe39c2782c3e31cc51f363e68f03907e1fd2780c16f02ba008a77fc15902d2008a731c5831cc53bf62c085269df718bc77cc42b08c13bde77085b09deb0f6c18884149de710ac31984609de3084431982509ddf0f7420d4eed8afa13c425e4eeb87b610623a4c8230e913ba641f87cc8eb3205c3ac481590462052773c57d09793b96319824e8fc320fc3f04ee38ea61fda39ec73d0fa11e4641987908e871d0c3e684e09dc33a2c3fb4edf907e20ba3f4c7ff0fd11cee39d87e49dbb161476dc3dd03d11f1e3e387f30ef93b6632484969ce716147394ed78c921b9a3e2c7c5105a203a76ac6530cd53b4e2ee867a9da3172c2e6867a9d9f39b441c4ecd80d2318a765c173088a14ba764c83d105d3b1e1ed84149d8b034c0f44ec3842608541e04ec1893e15aa75fc05101223af600480f09d771cf43a881148ebf1eec3a9c8330ebd1cfe39f87529d7308841ef82d4828b05141004eb7885a10bc2b54eb589fa14ea759c1490d3214a2758c57903b53abe74587ba9d5b0f84755c16303cd3aa63a187e10a753a9e16d8221063d3a960f481e507c205ea751c5790de13a860b581d49d3f06641004e9d8c0e111a74dc7750d0720ac3c046818156045207bc6810baa1a0a07ac0f5002203da3e0c7410f811e763a0879c9007165c38047318e62200c2e44e999d221c0274bc81910893a5603b819d03a53a4e17a8e91908a1e6640c87988f2b20fc3ca4e8f827a008a746c5010a513a2e41988309d1301440784e878f723a1641f87689d07211c3b8c7ff0ee120f641f883c9d0302ac16d4e7f876e0e2a73ec83d108a1d0c39e882f0fa21bcc2ab84de9cf70f6420a4e7987be0b5a73bc40f1ceb20f441f87b89ce7035c738c3e303d139be1f583c905fe103c05887bf03ba39b639f87649cd702c40ee8e69822a399e3af88330e9d39962c585b09cc705940f34e618ae60f240ed4e5f8b1e0fb40f94e5d811607522dac49d097516ce2da85530b65) (ReplayFast.packedGroup 6 0x43a2881c605046944062008418a1ff01dc0e950fd88021c9c77550fb87ae15e432f86f2a1f3058c1b050f784420d7a87ac5010a9543ce34c8360a1e313d42e150ef8c7e1302876c16b06c143ae02880f8a1d303a40fb50e788021c9c20d50e587fa1052871c5a11d3d1e2e192823b0f161e641784f758d720c947ba50e187f61bfc86fce8303e943763178458a1b7197c16d50d98cf21c0286bc599031e112c74b81f6a1ab052c0ed47d18e021f4426f50d3877e0b5a868c5010a49433e1de82d6a19b05c40f350cb8fba144a864c64b0dcd3dd67ba8702a18f13f429b50c58afe409a861c6b90dfd430639590b4a17f15ec85a90bd8aca149285dc3250f5942e638d8096a16f16742df50b58af616fa7f5c317012d3b467688fea8f3b1e743ea47e98fd2211a859c62f08b942c63048230a15f032c0f4422f808208ba856c1810d660e32855c5ff046142a62bf8edaa14f08c411785cb000e0932852c57f03d1428e030845aa1430ff420c509f8ea21dba839c5f720e5269e0e48f82934b269c07489a4a13b17fc84dc0370465426613390728fff12143ff4fc78bfa3f1a78fd07d06923c7a747c0591d1d425e09f83389fcf01647f381baa12b1694100509385ea1e643c5509180ba1eda847c05b0eb13f8e2eb8fe2a11b10441e050818c164202845c5a5040509ee13d8234a1130f04347c68f0671421e020860906b608d2842c7e30a6d420e32d82a0a10301142235011808640427aac6191ea941f61a4907ca0ff01843bf50778c4a41da83ec5f5043d41ee24e865ca0f30cb41c64f1f9e3e0e9a83bc4811f6141d6312864a8c7311ac31c507380560ab47a75071805e0d1c10f506f8fba1e82836c0370c1208d2835c55f0a9941a62e58232a0cf06540a350658bfe08ca831c5650b794186356852aa0bf189c126505d8c1608d282dc3db082a0ef416d50598072122404850578c1608ca82ac2c90465414e01b822e9e331e9c2f78f18a0a3015413e808ca09f015c24280909fbb015c7ee504d82c6412e1f08e7f8b0a079a262c6151cfd12fe25f856309893ffe09e8fff1f05408e8118d4aa093100c1c6504787fa105a822c7930f15410e2d790418f1a1fda81fc32d06b940f6318824c9edb0cd47b6503b8cb6028415050398dba170a81bc3ff083540d63568524a06718847e150318b0a409a817c405078120ce4198cd8a05b1d4c7304d71877207a231bc5eb0c6d20ce4198cd900ae35a42688ef90c5635c2762c62b1df139fe73f8ec4a057101c608c5a7040517b62be84ba848717b41214b2982be051a58bcb171652060c6084b17830e061458b424185c60902814c32d06bd409e1ee81e6a04b0ffc0fe50238a6a37ba810c2731ac5407e1978146a03b0a0402a8090a03728240c78a1ca03316140f250178b0240562938569097918fe2b385bc8c7b18fc2e3863ca02716840ff4833906635a2808c5231d393f8602b845a8fff015c3ff4f5d8b4e081279cc49f01513c4e2fc864a9cff3d7473f4ecb9d0a07ca762c04d05c618541204e7f8bda18e2735ce7f082d20fe374868b0dcd20ce2678d66905b304c538839717e920ae310864b0e4a3b42414c0b9004520962018f8490471cac04b481b8c423c5240cc7250b85205e2bf81e4901715f42e047598c5a0932002c7590009202636f8096900f18cc22f47ff8c4a117a3fec5730b5d1fce3918f388fe30f4c73547ef84223c4a3f6c04f1fc11f0e2c08eca843716147624207840e086a10fc207043d10e6210843884830824120413b8f8604ea3b9c7c30ee51d9e3e187668eab1f0c3aa47eb8ffe1ff23e9c7ff0fa51cd63f987348e971fcc3a547cb90321f2a3a8c8190ea11e8e41487a28f1b20cc3c6475790661d5a3cfc83f0f3d027641f809c8e8b205c3a247b3902e2092399c8230e650cae416832a8e5f20ac397468990361a222e4c80b0b911ec640485c88f5f201c2e4455d8fe215723d0c7ef0ab91e7e3f5855c8f1b1fb42ae43b38f660eca3c5c7b107651d5e3d783b286571e7c19547458f420caa14cc78d05311cce3c5829882771d5c09d409d8e8a0272002c73300091cbe39780048e6b1cd4002500f8afe3dba7dfc04f1f7d0e4621583909f6310ac7d84f8b841e3e2a10ec5f304393cfe2cc8f3e8f4f09b43d342a184260a82126c2110499092e108824a846f083c11b4235841e08d2118c20f046108ce107823284930844124445f8856117a19cc21506711436217850c845f083c1174ea387ae3a8a787c05f1e1d3fbe3178fee9e8710147a14ef180c63bc2806c3bf077a0e2a805c5010a9140260c880229fff03ac01142438c2a08247ff824285bf0d541e042d985b20ee416f500780ae3be2802c01901b13c5e02b87b78c563c5a3b2c76507661ffc3d947898f6e1e22801c5610a91400631486530bcd3cb62c68f2c9fff3d7431d4ffd811a00240794f0f84220e1c7874f938b0a3e4a7fdc7f70fb720cc3ed4ff9859e0c82779c0631de514860a0856a8a3b148428e4ff78412090a7fac6291f85094602f8211070e09427aac2091ea91f962ae87e510521fba051c0a30ad53fce02e8ef89ed3194c7b44ff180ba3daa7f7c42b00c2151c22f4fed8b0214a222ec42b00ae11727f5c6210c953fa6144864a9fcf006407c47ad907e1eb41d94fe581ae05da7f1c5dd0cfd3f861ba8fbe9fbf)) (q (ReplayFast.packedGroup 6 0x1c62949c17103d54a461878b6aa51f0c1c79052538b06494a946c29d20f54a2e37486e30c8a3f22944ce9b1fed4a1e2ca81f4a50b0c7c6cc528381b6080a940c0e1030607ba93fc7c1081d49f620183c0a0ab00f482a527b81ca0bd2866c3e1219949e60c792778b2a07ca93ac569097549ce0b5852aa4e305c4936526f8af2468a936c43b0a5549ae1df82dca4d30d4416e5267863e0b62932c6c50d9e179a931c14906460d82930c7950f7141261969048a4bf0f840f3524d8116435e11082928c730fcc86b46138c2618e2262c47109893e4e0048f929eff1ab47bf441b87fe106a31bc5891d69183e3078636a3e30c1c8f85175880a45d28efc501232546ee2cb91baa1f316548ef50e18b36438287bc3e121f143561e790d484830f7c87b404d809a09023a2c20d0e890cae106832a8533082c14c473384161cca912c59b2499430e1fa90c2a3f70f5c912427f84fe47ea89cc5752271269e02989a6a15f0f8c85750cd8b06433213dc5ff04f549761ff8f848d1f0f7473142d38c0a0b4a1aac3550d1d415e0229056a13b0a1c84e480780c6201a7c5c0451f1540062008f3120021c5292cc3fb1d0a20f492c525b87fe46f292cc59b249a07cc35981810a99495e0f59011234149562d085bea4a7079c0f4809f1e013dfe1968f7ea4a31c841e585710de2493e2cd882f10763a1441e87c103ea45cc1738f20a49b0fec37f50f387ae15e43a98e8b03b643cc751524b8aea05341eb81daa187164c8614fa18b3e3e82924c5772345491e2cd8e85107a49160f983790dfd490e3568528a2230f8c8885241819645aa91fc0cd232d48f6201832d033248ee365838ca47316243fe4f2f9e5e07ca899c5a7080e1c640cc91331eb948de0fa909f022d48d61f08e62800b026c0148004a46716540c281f288370c5420d52318b5e3ca437f522f8b4e101c38a522d8abe1594889c6ad222548ae0cc8403071148a61df83b704420b5a869c3df21a60d7a913c3df0442434c87b52258af20772911c6c90dc548862c281e89f931b1c7e44f5d880e3d7290fc3b107d20daa90ec3e905fe0a5c1d9836b86d60bba13ec05504fa0242169c03d05a608da8e0c59109fa470429c468f827e1a3a90dc053027a07240db503d80aa40f290cc43b092d485e02c80f8a42b00c42fb8f4e9ec7005c7b150718bee41c24d1c9a3135205344dc49a382a2053c4d15209807a4822909c5d50cd5484621d8524a41f01148b4520d8342073a905c1c90119482630282d3046541d62fc9074a40f18a433f5169859645a27e3c6251f8d48162ff82850c95480e2cd81f4a403001c07c41538af20f5c3794005800a054a8ffc4ad05b547f63648548886b00c42fb90730f8e10d28fdc6271e2547e60d086d1071947de01a81cea3eb17e476a51f393ea28448f8c2ff13d147be74d8f54a3db17e433551cf8082473a7b4c6291ed147ae0218f969ebf194c7af46118c2218ea8f4c34906ee24728f3c09b01fe02d231ec80f08c618f28f2c6a706c1478e2c791a4a3c3177c2ec867ea3bf06140f851dd8c66018c12651db82d60742301c6030c0214928ecc5a50da206b42a651d78cb215aa830c57321a905ce0b99060a3ab06940d58022a3a716342b9878ca3a3140429351cf86b6466a8e6c429085a12ea8ddc29701ca46ea8e5c4030b4a06b410051c9892e12443128ef8a38f15cc8d151c5880606640fe51c38b4a066c0ff51c189ba46fe39e87e6a37b16940cd8200a3770c048dcc3f90cf23a628dbc403035207f28dac573234646ce77185aea36313ac2c591af8ae6468c8d6cee30b6146ae2d981150eab1d5440051a981a607aa8d3c5690ace15328d2c1f5057b3c0c2d742b9857a0eb415c51a387a602c40ee51a189f212fa8cfc4fd0a2d46760b18362a32b0f1c17f9194a337182411b51998d92168c38a519782ca3f5a8b5c3e122d5465614b82baa2eb1b548ba519382ca149a8c8c19f03a5463e2bf8eaca31b03a48c5c67905e939d673a86fea31303340f2518788021ca48b24e938cf23a4c38151858c62092a8c1c16303a9460601a8090a2ff1cac20c517d85f6208a8bdc3dd0e3610628b1c59b07f61ae48b151798afe1ca48b8517780b609228a0d141106945d60d0838ca2e70fec2cd8700a2e3167c2df516f8b463cc28b6c0ab056945ae0b181e2a2d31814119479d85ea1e7426f50f3829243ca8b3c0e91a0d1a460a086910a1945961ec84189ee73dcc3815163831e1c0c74181f68f1f1eb43c782b6a2c3456417a515f80be09228aec6050461456e3658714a2b31dc43cd515784760bba8aac3dd2141454e1ec90a0a2a315ec85b514f8e4e025a8a6c3dd0831452e3ca82f4a293033476e51478b3e1c942df5145810a07528a1c59d0b8145063ee8516a27f1cd42e4513d8d323a8a89dc3ef0dfd44e61e886a10de144de3f4853aa26b13d42be85bca25f031c8975133a11e0e3a898c22106b944be05d8022a25b0c4c110828aa2570cb41b051298ace1302893c4310979449624f84c1224712f4890c603088d447e3598181071d44761228388a2373abc37951198ad2130288bcf730dfd44560678134a22705ac29451118afe3c1c0f3803b017e0554011510f8c5a092a882c3e32209443627a85bca217167c2de51098a0a051a883c2591bed1f7e3b387dea20b15fc85750e98b32) (q (ReplayFast.packedGroup 6 0x1d0e1ef822d0d560d7a37ec3eb060e0f7c19683cb081e1ee43dd8e85107a43cc57586fd0e86402237ec32d0806066437e838ca5973a143ca92cb0f594ade2cd92b68e7f1cfc08b516da48e20ba804d20315192b5e0cb90088dfb1acc33c86fc8e1b3f543868ad722da1c6c5ee8bab0d96147c14b922f0cda2cd49569160a2db0cb42028fd507964bf4385840f0f721eec74287911d1645b41f0816321ee0f041ae8699052a085c378856d0aa607ac0558b35056a07d40708b76a2db1eec3a9930895af1c347ea83cb25762b5c5ee8c1d166a2eac956829725ce4c240b1916d0ed61e5c986516d87c21e443ab832322d94b9e1e5875d1cda1e5490e4ad78e1a2b5c38d92e71e8d2b5e82680fb0e1a0c7419d86f709662b5a984cbab24de2ba256bd2bb1faa0f2c20787bb0ea62b5c07d84f909d2362a386c0fb0e1a4c2495680fb1faa4c24385832d22ea101498b871b0a3e2f7459a8c490d9619b4985838b0ede08e43cc82f6a62f1c2c1ef83cb081e1ee43dd8e851d1643cc571816321ee4c5c9814ae395c62aca96fc0d703c54a0e0a480ab0fdf197c25b4743951a0384559470d81f61c3419d86f7096603ec07a92ad09f2337c2748c3c8e1b169c203928317ba101c2d38fd501f60cec37b84b307964c14386866d0fde052496f8f210e3648bc61e8ae90d9213a47588c490eba112c2c88742a5bf05241e587bb0ea64cba3f7c0fb06761bdc2598fd50e1a101c2d3930509f21fbc790871b245e30f431486c909d21164624844b1b491fbe33692bb07be3f543dc87bb0f2a1d4c74582f5052a1fbc38d922f183a2ba4903839923f6194c5b580ab04420b723f7c3cb15ba4cb2386c4070b4e4a547a387ef0dba1b64364870d04420a3c96f8362a65f3ac4574532d86c60884386526187d60bdc9308f20a6571acc91751e586624792994c40701b63042984c3df065a4c228b6c35d0b0a085c8b681ea9d773aec3b753278b32063c992cb9d0896156c29f532389d21fc257ecafd15c64c2c9378ba695fb2bf49378a8ca6432ddc9378ab2a63f06448844b9d89d2112c26e4ad795ae49bc5ce531d81ea337298dce8703e52b8e546930b15c54c660ea81cf00a6024298bc56d01ae07aa98ac5790de54c4e19187aca62312cc619530f87ee07d2986c3f101c207bc1ba82eea35315e41eb930703b519ce17783b106fd18660b691a8813b03941f8829706020f542bc80b10fe249bc3ae87630f2a1eb43a8879305de0bd4193832902220aec15a8619047a19cc2648663004e027489f530b81c20fdc9435309880a48ac0cc83c11eba0a6c02d80f2a60f3b3c7515195816249bc8ca87930ec54c16980916aa6071a6437853018406027c95552ff80be093297ec5a71d3d4bee1e0820325f3029495552f782b605b4011475f8ebe103a94fc581253d4bce743840ea49b0d8c82b852a8e1f3a1c0fa470b87d60fb45844709a3aa0802383c2451ecd12ce6008c4f09661c2c38d92f30e121c1c36486dd0d961c3a90fc49f25550946147825103a51fbe12887ef00b63d72387cfd507964aec20787bb0ea61ee4742921f249a1c3c5d5524da5aa493418f808b04420a3c97ac7ef00b63042926d24d0e194bce94a8fd517ba2cd4945cf210f7249ee7428f3ea43f2f7459a8c1d1892038495a4fd5860e2f72385c51f25763d1c1e58bdd166a307418380e10e161acc3648c490b2a063c0fa839b0ede1db43b88a7d0f321e9490f839906fe2dac11c864901164874147822117551c2e28f8c1d07323b5c5b547058b963f52259cc4f180212cc38587050e3619b494592f325320f2c95d840f0f721e545d58bdd052e49ea979d2990cda0cb41c592f184722eac5ee83eb052e3c8493082f0a5171c2c382871b25153f9601d8fe4a5df18b410885e725db0a741e0528b87be19b41e58bdd060e0fac79087b90f761e54745928b25da1b94324870ca5db1a6435692eb8de215d4622528b865a0e2c11c82f1052a0f02259d28b09664ba494c866d17562cd45ee80e1052e4582974d22f0d964b9e95d92990cda2eac5ee829701ca0bd43cb87530e1f49bc574904d25a912ce25986410c922dac1cc92e518391c3660e839916d512ce37486a70dce1c3c38684b2a5cb0f7c19684051d4f0f0414e867e896f3a9c1b144b38d9218a435692d307be194c14e865907820cbc1a9850d05ba15ac25b84b3200d4b8e1df83b906bd4b860ab8022a5bf486c10052dd840205140db52db86621a5a96cca99074a28b296bc35f06c2010411952d594fa0e6c60e52d3933226542f34add8d321ab43788ea30aea2b72945c5cd0ba61744355928aa5a30cbc01152cf928e0e6447652cd8d561b9293ac581087649d429251619e7e0fdc8b052cb85de0dec0f752c987aa15e49378ecf0de54b1e3a9926ea58b056c011473f8e7e1efa961c49d093e0a82960ccdb19b2096c6715065807a419295dc3eb25754afe02e8492a57b08ec1828d76a5770fa45de52b9803a03ca95bc0e103e94ad60c781ee86cb49ac1b252b387823b0c14e85e6a55f03d495752b180be1fba957ccdd255b03940718b08a5570804101805901e54aa600c81b6a54f203c3bb8206a00f125c803848ea54b015412452a381ae2ba2950c31d1b314a7e21d84baa53b0c846cc529b81c616640fa5299861a2eaa94bd22f240e3d1a94ac5a7080e) (ReplayFast.packedGroup 6 0x4c1c937436b8ed61dbc3ab879906d52c261fe8b08a71f0ffc73d4ceb8ece33aa9c6c0b126f14c86559930726414e2e9bf838ca5230fdc1fc8b3696132ef4584929126414e1e1b687ac85731d8c3c982b8a23b188488e4f2f89fa1654797533b81ca0452948c3f32675399e7338118a20f15dc9c34ddfa52230ca63acc751bbe441c6454dd581b6045263acc7504ca09bc6ea47d18b2e1f42408c81510214e262bb83c9270f05340ed53859d0e4ada9c1c0e12639433e867841698eb31d412d8c7ca70305348cf53698bb2177c33d52bd87fe1062318cae9029a3112259c0f519a5092e25986310496100461952a38cf2339a125c4b3049630ca804c3d71d61092e31883bd26d2092c75c80970e364024951424b8c620ff495e936907fe4a941258096a6e7141c36186a725b54af69b4863107764af4110824110120a3295ec63107fa2dac60e9369257a2f729b4c63107fa307431883ff06220bec6278b6b17ba08ec9b4536d87f6166c7d59172a6cf0ddc6c34d09865a0e22682c0ab26d933ae41d86f499ab080402c820298af35dc66e82ed1b252f5e7be81fc95eb00cc046424b8496461412491770c4e017c57a871b0e4e4bbc5eb4af599d6315c5aa8af519aa0de46844c57a55a315c13a8d04a01308841ef83d7201209041ae869902923a8c7678eb0a01315e41eb83bf24523ae432f9008a5eb014c0d8511d8c461c62675c30516d518c6259863107be10546194ce38066023a318d36726e6338c5b5832d07be1d0c675838d0c621b1412692ed1ec533ae19683df01f6017c21b8ceb25ea4472675c32d07be44741ef81c919d60d729bfc63100b6093288ecf9f19d70afc1e04ce3a6ce4dcc8c291770492017c88e8ceb0496189c95292ad18a609d46714ceb95ea2d54669837919d544769b9936722394df60288f7c9f6b3ed4029808ca6f714342b55379a3f6399c088536987e24ab459a920326d21dba5ebcbbd17ae2f7c5848c618b2a0fec861818f1f55317e62f826b04c2358262fcc6104ae317a9bbd37704c6098463653779afe09d46305373a6e60f7c19692ed07161d0c36786c525a54dce9b99377183a2f7411d91650e4e03dc6c18679189d4dde9b38b6aa6eb0d441e04f779f863dda7fec0511ff94dce9b380fb063d4dc60a481d09bb7321c1358ddaa6df09b46b0536d9cda47ea97ac3df20a208ac97a536ba1e621029b4c79915b94d9e259831118654d9619693638d960e2a9b0c649051d4d7e02981b68fdf0f5c3f7535d8ea2045a9adc05f0eb108b611690d2a5d7443c8c28712a50b0ffc20a52578b4e4bea127c055049d4476124917700be07f231dc4630c753b3602a8f7a979b00d41b14acb9d0645ca516c1a9223912ce20584b28e0f1b2c917456d88621452259c3cb09661c7c7ea83ef081e1eec74586f70e5a28b41ef80fb250a0884565832d04820d7434c817125d512ce51683df0dfa0cec07d84b31d9a0884565832d04820d740a4816d02b615b420e84050d9626641e08707071515b67ea83cb01f615b441a883b0eb61f04947840f14aa2f7c5e683e700d61b2c54c81c68adb1a6437886ef0ada197c06b92569d9b3f5407d86fd067612cc04a831f14fa3b345b54add8cf22b729acc6d1035a0e329abc44b1c314d461e583ef26a14a4e2c19292a6a31c7c9a6c40f0f724d2e41e8b44a5df4614778824900be153a96cc4e9022d2b7607282f6945b3f5451686f7083a2b7437e8a2d07de1bdc20e935095bb0cb41f786fd07be0f2c20787bb1d1643cc56e824125b128b651692ef08394bd601a835ca5df1c6c565832d080a1b2c28f838b25cb18b49724acb8dfa4b52546c5a7080e4bd2516c3df0dfa03ec9ab934d0e164d2c1108a2d065a1b2c202874304820d741c6838b0d5a1a9c09e805f02ee06cc00785a325de1c62516c70b0dfa03ec9a787b90f763a141e587ef145a2acc565928115194d2e96c83c926954d5e5758bdf07961fbc9aac7bb1e414d369a682210dfa0f7c2d3840704023b0c9a99355065a1b2c1e0874304820d7494a838b053a1ab4353862d0bce003c0bb53558dfa4aec9a8d351269d4d4e197813d06b94d3e20783c9269d4d4637e80fb0f764d3c1e487eea69f28b41cd8acaa69b03ec37e8c4f25b2169c2038203269a0cb43659295211e0e2a9a6c3c925764d2e20787ef0f7530467a38c110cda036c17a534987961bc29a3c6d50e314d1607d80f5255a33b29a1c5970dfd4d060cd81cea67f1ab40b58362a4d70f7c935835ca67b1aac1148362a6773f0494d50d9844e0d725a2c59721b12bd65a280e115e94ce6028805903994cde3ae8b35266b3a1498153338c921ba2998c19f08aa153a997c30d265b103c98bc7b9261b3a1494d530387da4a6a856d225215a07ca973c5610ad2130a950c753061a4a0e3dd840ea2db0854968512987de45b2804c0ab0de63aae76791fa953306041c6470d8abe44a237ec0fb0e1a1cb420e8fd525421bf45ee47ef9d161d4c1ef857921e63ac48fd8ea30de60efc0a480ab0d321fba37ec70d083a3f541e5900907de103c3dd8e8b07be1cb437e916b1d563664164856d2606467237ed00907de1c3420e8fd50796103c3dd8e8b01f61bf456e928307be43cc1208acb07322a62941c3cb07de103c3dd8e8b15ba1d4c1ef83bf15d215e475891fb25061bca804c70d189d)))) (q (q (ReplayFast.packedGroup 6 0x30cc33692f0a7b70f5c5718c4f186608fc3dd875324de2eaa9ecd3ad074229f29ebd3ad27ab29f41d08c32835b1d743b187ad0f2606b204ec09d15d13f4601b919a835b0ec419e82b4813b02745d5926f0eba1e5437e8bdd06020a5c0d68c4e925f06647e8409d9756009404e8c1d15d20c944978bdca2671b2c899538ba38a06649c5922aa7a70fec94d53c98c0a4f2201ec03d27a317fc11a53cf81aa030c0118eff0666064c88453cda4de1d8c3c9875d1d0a02c41eb93cca797038c9e58baaa79b0ad41d7929b16694f2e937875d1d0a480c62753c9806e08d217bc66d0a3d0bce17b83af05e54f1e36881a10a5e47742a750db852a436c37953c5a70a15a47a253c38d321b8a9e0c7531d163ac41a5c34b1d454efe4af895b184e3f2422186a90a590d361a68ea297cb1aa4374409d813a2f929dec3cf0aee05440ed527987e649e29ddc19106714ee631186d6857302c415c926ea76f1d4c0ed505d808a4172497c29707aa49bc1f88764813b0094497893115822ecc04e8b84a76b014407953b3a7662f941cf8c0aa7670e541cc8beca7633a8c2bc88391cda43529d7c00b002602329d6c02518014eae35485e699d715e41eb8ceb23f54ea62b384bca74f041463153a5800e05da9d1c36100820d7a9d0c59b07f607ca9cfc3fb248d4e6e019827ca4070fec901452d8b02130c2b4852ca72f4de401b835c990f098c643524d8d5a49329cac5ff0bf60d8a9c8c501270b10ec77e4f8f8c0219aa377cf8f0ddd437e8b983fb0b36437a9bcc35d0c1208ca9acc0511ed54c8e302866aa6431ae43815313a73a1c02988c5012423160490853078352068c01152e987e64a6a965c3f50b3648941be81f2a58b00ec01e8362a5872dac1858baa9e37160478d52af880e4c0294cc00701e5420e05290828c3316141f08618a1b314242b542bb87c205b486c424b878e103a012d299004a0f8412585a7080e3b0c66a90ad2501092e07d824b05760c745ee9391255d4a0686683e10b0a413410d8f9325010aee94c872705754a6615d871b17ba4e5c8dd8c4ea5034b1492f527d8d3205248cf518b88064d62856c5851d6d3aa635685831d512dde2cd83fb1d0a20f485642bb85762ddc1258ae3231603ec18e919525d23d1a8cac0fb255d456e202915a8c130d743048360a3172ddc619513f88060e2a516c40314593fde196927c8577092c5bb8ae301f60aea571d29915c62f1a757d385047d3aa60b88e8c96ef00941f09101004a0f8495e8b351d52092c01283e117562f7420c92bd25220ff45bb80e1052e0c041ea836b18393aa604b8a7d01f6092c18d802507c2058c8b283bb06ba3a4e14181d498471dc41d94bad8b2e3a4a5d3c28d052601547864b99a5860f025bbd2b72502307a088d09f02212c2601a817695c70c1c1808b98954b0fbc207421784720e2a012cae9042e2f7407d840b04964a640128579063a36549cb91950dd639ba11fc3ef0e3e103a10bc217186508f611f823d227d1a2e02c81b0842f2f741ec802504961a2c196835f06c2085c0a4939107ae3ac43b18793175602c4418c29705691bf639387068d172f741ec8025272e0a5c05883d304964e44937875d0ec61e4c15a8217183a0d7c1f893128c63189c786453b8b223ba43f084df0ab614ea17ac401004f1c9c8b2402595d2009412580fb0c62009c18e8bdd27220bd466e8bab016232c47c4803b0066349463181c514f919de757840e85eb036c070902b1669009e012869904961a2c37e8831004d0aee18e80498e5a10746cc4027989e02c41e9833b24de0fe414b83010eba1d8c73687950f5a1d443c982f505de083408882bb056a19dc338804904b217cc013821f0eea1a0c7fb8329243a2574398483184961a6401280e50dfb2f1c990871f17bd1a2e5cc8b77175a0f2494c83eb0e3e103c7578ea28c63092c19d80fb0dfa2f1c5cc857924de0c043ae87950c624c4461180e5264518c65cc8bc706020a5c0d6c3f901ca462a012c02515d1037e1ff820281bb160425d402595c62a945ee802501ba02c41e9829704964e441ec83ff0d3203ec983926f0e361d743b184171e8e48bc3ca8793063619b43458629056a085c072937905ea0bcc03383f104720a3c60e85fb065a4b4c32d83c081bb092c52683ff0d5a1c9c8cc8ba1245e1c1c5d3924b0d662e3c27e85910eba061c754402595d22b8c55283ff17ba4e5c05883d3052e092c9c883d90d320cec07d93070af249bc38d8a7d0eba1d8c3b084170d5a1e543c987dd06360aec15a8253132e264c6278c450c62198c10b83f9233e1eb4624832306ba009417793790472019c035828f0c9230f2012c5a501b6037c06e8205035a3d2c60e8025064e20c410f4afd8b4a06b41024aa595c60f6434c8b09272a100420c871b166a4b2c1fb80e1049629345528ea3105e20e47428e6d250207bc57e8b8f03021b5483c5395a72a2c261ec869904964c8438d8b0908312b8e1ec8ae307fe10649cb871b27354e767368846a7371a64965d30715d12b8e5ee939508024e5c59a8bdd272a0fdc070829704964e44965832d22ea4e64571876f0f324d9411c82eea73349bc3ae8e8526163122965c24b27222ba41ea83f701c20a5c937875d259630729cbc24b17554e56125939397564a4459a8ae924de1d7474292b7189d4e461808baaa60f) (ReplayFast.packedGroup 6 0x2b02930c0e1246d2f7e1fc92b685730f6c85042b58b4a3eda024c17f07b601245b590a1057105fe15a8049258605fc07d840b25391e8e9308b6a845f42c48ae8f9d1f1608bc296417f82fe0ad69d682b517be1e8c619526184322eaa3d1d2611756012401282190f4602ac76e526180922daa5efc2b5009202740128ae9175602c410c87a3997e3e746ba42b5804a0ad4600434f8da206ca15ac2b51866455460e8325009203ec18d8c1117bd0ad604e802518020ad415cc39518390ad604e802518022eac10c8ae901620f3c02492c326120ae43b187610dd61e4c3d182b507620e8c1a78a7d0292073c0cc93cb166901261298049189d3f5606981e4978f06640e74049978e102c7ea8049178e027401293d91802102c07d831d083a3f541f783c5081e1eec7458f052272311290fc3cb0de540de36185070a913d7e2b3921e9d63053c8cf4c15852e0f343ab4c1187ba40da605c3d10de92f7e0128bab17ba4ab46008b35079a0a5c9488c2324052f1e04e8bc717be30ca1a1c7910eae0d0c15b4bdf8b8a2f7a10bc76b0ede1d5c3cc8323042e0bba5efcb35013a0f745ee929117560a5c1ea80251802313c95b876b0eae0c948508c1c978f30cc559c3dd2579027604e8b6a94d33fb42b482c0813b2ba49d68a69013a2acc608870b0e360f0c7ea93fa95672acca038a6918224f7c7ea9195182a4d12534c02518022acc2d38a691d3e3d7c38d809d0786501c6198fd525764fea1a6c34d1d6129a67af871b013a0ed41db940715662f1ca0393ff280e29a495d934f0f761d4c5ef4a6994d215e460590d4978f40ac06d871b0d964a541c5866d04722f1c7ea9260978f4ffc5e35261978e49849ea4bc7978e0bcc97887969ebf00946008ab3280e1c1c9ee4e3b893a481a488c44b1c750b062c084c32812130204ecae9182202741608fd5232902769d68c1127be2acc60882c1013a502c9df89110e362bac5e893d50d9606642038ec3252a0e3c1c68245077e0cd49e782db0cd23d7a9eac3a114a94efe18383c90e360fac20787bb0e364bc29ccc01b002a03ba7e4c019002603ca757c445008d0b061608ae89d271b247db42c1804a3004160940727b90b060128c0107ae2acca0382c105f630443858c1527f5309e3658718982b0f5c01280fb0e362f747a18b35255a3124985876b01ea1d4c9ea8eb102920d1c7498cd89823501c61942c195d20094600809d1566501c9eb8c11079e0bec1608c15184e47ec75880ab18664aec20787b90f763a2c98a8ea30cbe1a641a287ad052a0b7414286e4984f1d4c3dd8c332576103a60acaeb079e0bec01286d91d5e3ac40a48c150726101c761895f1f92309a60ac4071d8600944a38c151f9314ac7f6844327c24bb47e44eaf879e1d4c3dd8eaf178e4aec9cc4eaf9e4230ca605c7530f765034605839b18650b065599407013a48bc1e782fb004a3abc14a82c3053a0b049df87531cda1eec605832507660fa4a0753bf95d60f3c7588149277e4aec20787b90f761eb474593e6a81f0fc45e34c0b977a3c846054c118e360f3c20382fb004a2f7460e83f1064a3abc14a87570f2e3042757d22f0d82101c2d383c11d5e0ce29ebcab3013a1b2c94a80fb27ae06647ae838f048a091c13b8f76a7af501c9eb540d94aa3c84534540b8e0e2acaa04c43b09f1501e55990fd013950161ed831121cd4fe632f82d8a1770fc485d53eb8daa3eda34ac6950a120ce29a6ce8527a54d2e19a838aa66f120c047450b8a161a5a7b9c3f51ee60dfa990c4f91b7548669788ae89fbf3f7c14550db8bb6178433d4eaf828608025efc3cf27d629f2588c64924312ace5598b6a9583164c9904ab39566436c3858ac117be2cdc205841d262e4a3a560cbdd1566436c3858025060e4cdc5608b1107923aba99bd0db15661c2c1e28307081610749a650db989e4eb4559809d17ba4cdc6198ae927f20c441ed83cf252230742bc8325269647ec055940510823a2c86d8756a80b4a445a253f9862242e29f9c65f0d321bd299bcc3307b60c448724c359d623a8c0a4933698074f7c6004aeba77a3b3c89c4ab3a7e600945598aeb17be300c61a841d27f24a3aa01c22300fe0a4a9a5d34b0eb950069788840a7fb083c108828ca6ab1b443734ab3a7e6009420e935515662ecc5e383cf1faa4ff29aad3f3083a00949ff935518014ffe7ea8c32a7fb0fbc9fdc40f27f34bc43dd4437886e1b9a9aacae918664bc49aa53d5a7aa30029fbc3ff1dd54fce9f98b6aa7eb313c33c8bdca7e702749f8c31127df0ffc76353ed86660e329f5c14b1d614fa6417875d079e3ac49f3c3451d454f96359838a9fa30a347e882909647038c59150f981c643e2625c59518954c7618e931ca68f10149a353e3876e0e329ccc40f07261c6c3838bbc95fb100c57e5045868e0cfc82282b4835b0f340d6409d813a2ba29c9c4050d963cea04ec09d17554cde34c8e8c9cd70ff439386cb1cd5027604e9393266e49ba9c9c09d272649bc3ae8e85166a4ba460e5393813a4e4c61984050e4e46645ee939916694e4e04e939317b94f061cb83a118154bc61eb93c0813b027457493ad25e24f729f0c5050a060ce29efc39318394f7660e839318654f6e20385a720563d1c8cc820119aa06dc0a1908307814bc6571840327ae06649ed85a70e0e1b2c38d8719071e)) (q (ReplayFast.packedGroup 6 0x517686a8fc12465516e2c683cb0b621fd43fb883d1d1644ec37886b30d321b92876c32d21d9516631284589377472c4dd54578ae627028a0d1390d424502a2ac3cf03b5514e02d905ea8a30fec0fb544f87f248c28c9c583232549c63569270a56b0fcc95a539b824a4e6a98fc159263d2d161fc8b449eff0f847bf50618af6495220dc3db0835142e1e79060866f0cdc285521d8f3648723c5c3f10f153dd61fa8f749fff01647ff525187f24942927c3f5176d08b62fd822c9e570fac9274b618b1a3cac2d74b4f96c22d3c6308af297830fbc1f583e9178151362fe847d088d512e6468471192951261ea86f0a88f0f4c0ee544583423f62a21cf211619419e0ab9066a85717f4a1554418b1a163c2c48b32a87f03849e0543d87da48caa1dc05f1f054e9e3a991fb01560f7c16d83bf21e53a0687991fb077e3a02987c2e7240537fe070930e994310241e04c638fee16c2629c06108bd3146008800701b1043e2c7875d0ea63a143fb81f5020e16c2084cc6318a2314c0848ca082074e9c0818c53021e337a137c26f04b237fa32ec29f0cb950e62c68f36a86f0f2479b54358b96117aa19c5690ac614a2a18c307061a2deaa17c3bb076a0d7aa12c20f2849029605283c0865f002c197815f26f14a4e1f092929653148c25e48e78a0a2ca246dc4751c5d213e47388db060e213aa16d2f703cd322e3a092029907320c645542b807e111aa14c0ab284f0f240ee542584260b5aa11cc8904d6377211fc3cb047d419e2849066a84317f4223511787ea445c1bf541f9d0e092aa0ec3ef0ced506e4f589f705fe284aa0cc3fd1de148c62c69230990709cc138825d19054dee197833126f5505e1f0916d06c20d7c10792f6a82b161425d5413830240baa08c20f04220a3aa07c3e91e694fe610793f890a7163c3a081f090a323e442982ff10a123e6186830711f10326064802296530cbc5944b4387ee2d0a833c32f20cd0af62c782bd03e150361f6840e82074e9c081810718d1502e357835ea8134a542038fef04014ace1ef92b2a80f06540e744c59b1a36c46be8dbd19c213146cf53ff876a1c629fdcdbd04c635f2970c03b25c14fe6108828aa7bb38e4722846f19214f6e01a92e10125314608180ff18a14ece9d993db27ba32d29f3c18f205d4f7607e8c68a7b704040828c50a7b3015c01b8090a7af3c0c0f953b399be32840858c52a74f33749d38d8aa05f163c15e81f29c070cb48174df78b1216ba6f3c1c9040132066f38df704b609bc6404df798ee09946eb4de79bce325412c8e029917322c6fb827518f9322e130826319154b461978157028d360e02c805b1a11279612b8d6293a7274c4f24b7387c22cf676192d107812cee17382e31b05279659d89e527662cf259dcb7316860c2c4f749d39676274a33bc3cb0cee4d229ead3d727aa0c1c1878aeea7af271c4e5830313894f56581830515e54f3e0669220a79b163c1f693cb8b623c0c0fa53c187ee478a9d9c2fd060227628d2c58f07da469269bcc89038a34da4efcd51191206fc69b49d393a6277c18489d496770c34183830f16754eb62c48536a7570f545b952a980224aa24e9c2ff0606274a4f2c30505fa27929a2c013000e05f298ac6a527552cde1f783ed166d4c2617e930896ab2d541025309852e0bc297dcf9d097d4b5677f81d4a55b2dac1d18a7ca3bf0f5c3a98e8b23f64c5405593f8a32b3b243795101864a3052836c5f90c021b8204ec09d00924ffa75ec7c720e130462c191de81df4e6407785e697db014475e808e96bb01640d94ae380be3c3204ec09d15c64652302cf8b046e181425d4b5587060f0204ec04901f60c74739809c8d173d6c3454049813a01241ee910095c7012404e85a71332101c100902b17da2b8c1f0816322d63b0c04f8ad7006607525a5d3b316aa2d2c1c98b5c95c74ab4601809d15c630446194bed8092101c8cc809d0b4e4ab41008cd501f606dc0a18bed07c64bea5f6c049255a02745718c1127b60f845f64ddf852e424a5f6cbed14f92b8e07d8ddf063e377c024809d01f60c741f18ae2964703440b081e295c7101c2d382011e8e48bc5718b2307053dde2038707233206da7b8c0fb06390e0e1c18f7097db4f0496a8bec9bbf2acc04e4b23a45e3d1c31485a7080e335481583df04423dda571c4072795027604e9309268a4f3457182531bbe009402480fb27661b2c28f906d1646358c2ff82350012001c06a803701e2318e6588c6301fa3372591c2531bbe095c6bb908f19ba2c8c1cf93aca0db094c3708d8f04ea09b4631906d1ac54f360249309013a1c1c01293b2a533002494c53cba5da481a9dfc009000e03c29a7c03701193d8e12b8d6881df3d8c00e80eea68b03ec04e8253063e4c260248ae307b6440295dc23700820752956c70700913dc60a1869295c72eac95d8ae31ee22ba404e8025279a08646004f7180923d1c91792bb255a009420385a720563a7c100908303223dc296fc22700fe0a2a7b8c3e51ee11a4e3498338a5870e340c081f6a577027412980fb256f0c6c04b52ad813a009453e83a318014a7630086b09fab16140b08fd49d233a4417952918d5a43b2822c19f00a2074a384c5a50e1106b60d6904503bd01260248c4e82ff0f8c96f4049804a30040bf8e73013a01241cf8c329927096c6494ac187ea) (q (ReplayFast.packedGroup 6 0x1b2c56c8c3b187e1c7c1f785930dfe325c42041738dba1b6c2fc85fd28da10cc13e86dd0db619142ff85f90bfa191c02486230f8e333c5b680490dba188c36d86450bfe17e42fe864704fa05cc21987c7199e30341ce8a6b233a2b441b185cf18f2357c3648c370e3a17a46194d5f82921acc61786d71abe19446194d5f89fa4eb43f18c978ea6402263cc27d0db617fc1b180490dba188c32285f90bfa191c21987c7199e30341ce8a6b08d2325c0e48c7918661c7461b86c9089630ba667c6d10d960cb46178c370e860d7c5cd8dd9199e1c74619946714220c7c18593568f8f1f1c36886cb065a0d7c6ec8ccf0e461c7c206841d189a519c18f9356999f394c6f88e43272a099c2328e291c9604ac18f47c787321f1c5b6ce531be24e5412b824f219d1f1e391871f183a3084328c57d228d10ce0b984330db617fc13e836302921b7432285f90bfa191c02486b316be333c64b84690ca206f48ce8a9b0f8e2d5c5b6871f16de4024364875d16d21f842c890c696db390c7f78ee51abe0dd470547c786d21b2c9cd8b6f1e3e1c7c6f84651a55a41c452087c70d961944a338b6c999f191c0248b5f0db617fc13e942f06c6191401a8ccf255a413c8384ccf8c8e01245af86db0bfe09f41b186dd039231e45b587231b8d31e636d85ff285e191c2fe85f90c8a173c31186dd0afa519c8a390b718f2342436b45e98afa42da0b9c6dd0db619142ff85f90bfa191c024827d02e60f2c1b181490d6617a48ce933f15be2d942bc8399182e1b44365832d1882311c3a1871f0b262e8ca3b8e5322760acc420875303bd17a636e86db0c8a17fc2fc85fd0c8e012413e81730bd24ab483886cb065a1d0c9c383a51502293c38f830928ee394c71482b3272a0c7c0928ccea70f2dbc38f946ea55b0e641cd8a40a0e32d5c1d28a6282e750bc5af8c29267e05cc535806f073a303464b904f8126014c02a8d089a7f167c64dc57d0b7d09f636e86db0bfa191c024904f17de2d3413e852b02921acc1d2839914ba2f9c0b286d10d962b0c5fe8c050e3e164c89d88410ea6398485f8c0084fb191c8278b4d00922fbc36e86db0c8a17fc2fc85fd255a2fdc1cc8be70d964e1c38f946d1be2326c729851104ce095c64b8d3f1c52433c01a907104f94ab68278647169a01245f786dd0db60e645f386cb255a3012827c6dd0db617fc2fc85fd0092413ca39947528f651e41a48de8a8f31bac36e9478a8f70e5460686cb186e396438e90bf186551d61cf94738c8e01245af947528e6191c0248b5f0dba1b2c5b7871f28f30d24a3bc5ff1be151d6323804916be17f436d852b0d660e4c1d08b5714821b44365816516d22dbc54d85930e3e3a8c764913aa09f1b7436d86470092413c5af8b650d424e6ca39c39316ad4e6e3658b6f255b1c7c72c504f8dba1b6c32285ff0bf217f4024839f18521a841ca8c0d0d9630dc72c8ded1ca21c741338257068e4e546198e25219e34f4a33803504f938863908c048f471e8c6004dd9876a0edc7f78807071131e67878e2103a51cde12b8c7e80934e6c02446ed8ad2158c2924373a57a025c1ed831a80930dcc32385fd0bf217fc32285cd0b9e1b6c31186dd0e6e025c17d92ad07b631e403392bd209e1bb40248dd928e9413e3228647012a17f42e786db0c461b7429581690392413ca3990f50a02157c2924dd98db617e46ec8e50a8eb30e45e98a19165a13b41fb80e10b1e48daa39c4192142100436b4dd98dba1b6c2ff946b0d4237629c3cc050d42311a63cc6dd0bfe17e43238373255a0f6c63c90a123094ade2ce90f4a3034d148c040498092287a956c6dd0db619142ff85f90bfa191c1b98737256d376636e86db0c8a17fc2fc85fd0c8e0dcc39b8a0117ea01b46f48c9704ae4e1c7024c85a55a300239bc0970e6e32149d28125097d32160e98f0f18f3376463c82571909376613582611bb151c62c085250ad2037409484c2a8d31604292546789ea519a9d2c12b012d4e569ca91f6a7370dcc2fc85ff0db61b748fb826b04ae325c9c390cea72b09ac64b53878c8e40f28fbcded0dd637c2867ce0b0dd6381a710d1f720391cde6f4873704ae099c64b8e051c420254838d39b025612fa64dc26b1be11cde1358de886e7191c2fe85f90b9a173c31186dd06e61bb439b47c980264e9239bd46709ea0c6c41146ed8afa0f6c376873708311f1e64d8b628ef30f6c867473787fa51a2376c67f1e65194623481c31c863fbc6af43738dba1b6c32285ff0bf217f432385e916d61cdc5b283731cb21a84a358b4c86e71b7436d85f90bfa191c3228b6328da10cc359871d16de100436586c916ae2da41b986a122ca2d321b9c4fd0b1215c42fc85ff0bd239446f686ed0f8e1de440a87c90a2e1f643cf83730ca20aa433247c982920d1c9ca8b4c86e71f8431b8373270d1f1e27e9071043e485428b832505521f643f087ad06e618da39bd46d0a1e1604292856901ba130ca3787c71ca237b401884390f921cdc90a82af1c4a04a427c47c78dd61f1c6f4546f9be239643e3c03120fa1f1c21c546d9c6a38dc3758e329937290403589da992f325c64e86eb193551aea179164a8d342dc36b54678afa3eec2dd4ffb9ff616b2384c3ff0e1151960c183f3205d518e2bd8e8c86cb0f7c1108364a8c30024003808125a9517e8048fc103e5) (ReplayFast.packedGroup 6 0x20842af8ead112d1f1e41e8e85085651148fe88a512a2058c2c6939526821acc45f854f0302397a3d9c58d27291e1e79485aa8efb1b7494a4779850e08d23a4c0e319cd19ee3a4867a8e9713dc40c47498afa3ada33dc9a10bbe176433d94a11b811af62ce85488beb1ac437444b1824225da219c59d0a9510361ff908a8757039468343a9850e192a103c57f0b7d04862148d9f292a04842328db082431af421994b1294e1d241438289024237c420683aa824352542fa86bd0866529c2588429040e38dc7298ca502423462103c6bd086652c4a538749050e0a24258840d040e0abc4b28779120d081e35e840d292a17d402782072962529c3a484b104a6118c00b800f085238cc36d8dcf1eca0ddc3c187870eee1eac83983a9199606f43a545f58d7a10cca5394b10e920a04705840d05120eae04b8964840f10cca5894a70e920a042588207219e3812103c6bd086652c4a53874909625254129804f07561e0c1038b6c87570a1c12984290eee17d46668c79075517d68fb8de887571f1c71942078e921e14a4a861f2962094c35e804d0866529c3a482870962118c00b800f085210343f6877d011e081c95c8cf2840f06f43d983ab0f521ddc66685f520fa081c01882af1c65333671a8ccd1ca11ece1a383491a7a07246ae477da74a259235ed4b1294e1d241448d8c886752c4a53874905020a1c144949504a610a436f86dd086638546ee8df51c4a389c018804f0d7910ce3a486dd0dbe52c4a538281050e0a24258949504a610a43be804f0f662db43c187770866378c71a8c798be631e2219d4b104a6529c3a4828905021b74a4a84b1050e1b7c3be8433009e2db43c1877708521ecc6668cf30243048495c4ccd855e48525b6cf551eca177c2ec867f1ca91ece7198de91b9e394401886bd9d363d92219d495296212c4a53874905120a1c14086df0efa187c1298429009a1e0c3bb843316da38ca219d495296212c4a53874905120a1c14086df0efa187c129804d0f061ddc21484d90d7a17cc1578207194a10ca35ed495296212c4a53874905120a1c14085d90dbe1b743be861f04a601343c387b30bbe37b46f783771bd61a1435e86f70cf5329615793ac8efb375c7028e07055e0d24483922712751d2e093808e8e9310a4a579494896312d425845c78abe079a258d1cd096252c412994a708c6005c007842d085210bc00e856b194a1d24a4193691c9e33341448287203a388c6f585c71a2a03c42d084f88e9347346de94a702560484a588ca504a60a1c1408d0319f9171e01582ad23ce1d2c3be8f4f242a171c3a48dfa9a07363465b8d7d1cea35aa67ed0331a2932968e694952962094ca538429296e048409594b3050e0a0426c8d0b1a0632946798cfd20e6013c8f754b3a9665252a5bc42d096210bc2b5846309f2007400b85a101e25254a5ac4d919c14736a4a8467239952ce26c8d12a573005c95c54b18856369c23185d90ba2192c21494af9b7a119c6cf54ad92ca1c844d054778bbe17642e885e328ed52ae38e89a0a95350bc79251fd8b4647f2a53c42b085252966cf8da708d231aa770c5af1dc24d22a51c9871169528633c8916a93f16dc944c5b90ad5261e2148d9f130e4a24a4a84671b7952562158da6a51310ac6d392891b8d3a6e74d907ca513473423484630bb217443c286df18d6370c6e2861b0c96094c14382811ad635f4018804f06ee4a2483e5491829a34a2767cecf20113af619683df226125ae105820d0ead21e643c928f12d5261e4c394951d7a25daa47c32d21e547f6215842f23f9261ea4885791cca473421487f70ea63a2ca47900923f63a8c0a9814901561a6432f852d130d527621584290c92022c249549b8292402275ec4f11d7952663fb94978b1616baa48d49109ca525475ec57d1d7952562ef85d90ba2178c969549390d60094499549189ca10a42c587fd0fee1d4c74591fb02a602ac32f84be9d9f3b3c0a9548f8ea63a2c80485111d45523634c814923513ade2cf8eb6a39b10a46cf4ebd885a10a48e684bd0cbe3aae05584399d56054a017c02f0bee099c75e8438a9170f7492954899b7a36c42358da6a90f36f41398d8c902317cc4085485819e415a6c7c26704da363a309cce1099e36c2134c5ef04d2184aa41c59f09f1204615782671e9d183e408860ea90311fc7f0520b80a6482aa3fc67916dd51f69d7817aa8f7134c3cf535d8ff601a49ae547982560252a3bc9a10e3a4b4aa3ac679187d516e2b8945aa8e7473c37241738e3e05caa37c72d0dc151b607a80a8a8cf13c484053ad8c3e09540268e9b24294e6e8b2817ca72b1c8489d538787da163c79b535781c613ac9e650c78f7e41c63f587fc804f101c0135065829a4024827cee324713cee2008f3a9fd316841ff82009d4f0f7c75345458a8a437273ac02b055a479c3a4874b0b8e1df484c47858dba371a3a4c04d23ce1d243c247818f023efa6edc0490c46192a63dcddb04c2095c63d4e4b819a12fa472c49d0981238647088e507262372714ce9b0fd9377e028808e9bb30a1416490648fcb1f9429f4d5f87e2377a667c48d1fd131e61a482af040d2db66f48e510f8f00c483e4433869238d213ec75f1cc105ce1f785931cea08fa024c0490c8e17fc32286db0d6609f41b1814902e62d8c61283a5073229c4609919d0da2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfa713c00f1e013896007912e9c47003c7ff4e07801e3d9a2f3c00f0bcd008e00780229c0b168c36487109bdf37b468a84cf1c7d37b626684d11a191de601b87788e7315c42c687389bd713f46f4c5752281378e4be882e9bbb42cc2a5424f8c4e0a041274dd79c5241f26e7cbd90cf231326d7d475179d049e0938ce2828b00d402981c9011d05060a08145076a079a6a0c4eb1cc934f61f683c90ae607743a9810f2505347e9478e8717bd26861df83b906b92666024864a8193003c05e80c89053003c062882892e7002c7d9496582c644c249dcb451d063cfa48bc4d7208521ce186824a8df713ac79b432b86561eb233dc59309fa15bc2d587f5107a1f8437d947b0a6d005e2d8934d0fe9003e00b800f0cf624ec4cc400f92e6005c4b289a1001e21cc68c8307122d34661f7858d112315c4448497d907a2d124a6d02d0fed24361e58f9a824346947cd82e716c1003e090800f12e50a862cf8710801f34640078017054225344be890d18db0fbc45cc571113f19e45b042a1801e005ca568c6d0fea20f4150889f117131b60078017295a162c2d485710b621cb463642a189e60a8268cc01712c9340e202871699fb0c5494248b581b622d24d0c00f1341227e5a2889e99e70c547634ccd8b1616b2652ccdf1b6e136626c8da4930f0ff483c48b59676315a215c0cb05a900760a481da802f19ec4cc8017199a261a00bc8b52292007400b80f323c210ac6524ccd801e52aa665c3fb246532966e08c79a96a369a389c4010e2531b68f0842b1b5e13346e947398e721bca5e3c4eb0b612db61ee90e48fa30fe433c80e50fa1263e06784bc930715d427e814f228125de08f883292e719ec4cc4971847635024aac3f51e5925364aa872112f910b611b8292885346548b942a1885a10a4150494587d6103a468c3d30562077245cc987117122be75d81f485431614457402187ba1052007c021002e0a8400785a7080e234439389449283071468f48d1801e169c856894091230f2c79a400f854222440078971054210144a6919911a1246e2b9891a91a324ec468494d801e25c4150871b23fa2346a51858b085a10a40668585097a1394468493b8e462592448c00f112225941cd894c91a322444688965131e15c449d400f8e4e10048b28727054210048cc8021002e06cc448914d001e05d47cc497192e225cc393896492e7007400b80f112e22344150802111222594439840101c646640d9898f030a335a4b8c8d110e615c44b6c72326ad257e2b983c9270d25462b883cb270d1df63be8f46928322d44a08964928f10044a3489f930e227a4a3c727229925167bb8200898f131c3c649418e46261a49dc907287924ce3919348924b101c8cc491f8ae61fc248dc5ad1dc6142a483cf030b5923f620286cb27c6411a47ac3f728b923c6055944691db0fdc93048eb8806066483c48e98d5a49ca471c67f1e8d1f7e9de87df0a2d237e2698536918b0bfc45fc29701d24582457c0cd097922ae0c18d1c914f161406681ea914b0f64895489b880e46f2435c58523112156196840524751f1e2348c6c8bc71c6c04e45df880e4aaa2ecc08703a9174619684b187fa0e22217c22106c50a8615089650bbe0cec33d85d90ba2005c00785e3085210bc258949d046a1f1c47688550e36261c457919313061ac43508d7304ae09346c248558cf610ac214809d10d6021c27984908f8f1f1c200872708320f6c48384b1293a23c42ef84b1293a1744007833b046a213e10c8d6a8f8f1f1c427871d2945213e33d88b928ee261a3e3c5d1001e177c19d84b1293a08d42f18429085e464c3588dc3069235aa2efc5df130e22d4826893a8bbf0a8433d871b0f8e1c744b2893b0bbe26823e3c71b12be24cca3b85df88024592150c67b0bbe17642e885e30f8e226c15047c7927619ec2ef85d90ba2178c3e3884f11362152427c67b0bbe17642e885e3109e226e39192d2909f1f1ca4e8987073e226a3e3c67b024210a421789730e46261c3e388a7232615c4427896d10f31fdc745913890ab0a8442a85710f8e10a4217949d23260e7c47588e90b12217e39c913890ab19ec0908973126652741cf88ec85431f1c4c3867b209a22bc45585710b120a843df87eb0b5d0a8682689870242229ca4e889b07320a82427cdf712e10a864c3894d065a0a8411f885f293a22d4196833b081619ec00783e102c643dc9bc8bc70d324904a4993d5109e4944187885490bf261c33d812112e6229c2b8858d21ee1a6477042a1865a261c09085df0bb2005c00e885f114e25f41f081630fda380c1ae824d04420a8242fc987293a217c04391831169217e20585d9002e09343f6887912351fb620293648f8f0f2c4c38121085647f4a2287ed128222944a8949d07de238c3e3840f073e0c24187891f11fa490442f47c7885651142178429114a464c4a2867b128e1ee43dd87c71d1644e448f47ed885651148fe8121117e1fb44be949d073223d245fc67b024225cca4e92ce8fdb04843f6839307322494a4e88de912f1cb437147ed8ae20f2c4c387ed0de6197c9a486990b1a0fa4090842d08520e6444b949d114e058c9a088c5248e1fd42d884e52829225e2e8800f1136058c8ce817f04651fb68fe8121105e1f1c1cc87ed12fa527447a47ed87d220f4215842f0b1a491c9ca86b30a92) (ReplayFast.packedGroup 6 0x83c9a6800308be036400f801503c223fc1c8808b04861e040d9489d89e2403a3c0c4030d32005400d80f320563e1498a872d2665090e07d8003041e084410a83890806090a22fc34919590e46108821503c203ec0068015011e48ac001820f04874e6412180e3041e000c07d93990486039445d4243869233620f0c8ff269a03ec107821105160a3c18e8211001a085400d83fd07161b7485083dd03c1000e47f80fb0422083c00183fd048623fc44e800307fa03ec108845f071e1b6c1c8445f918203ec0068015011e06f41b4934d11fe000c20183b504a6176c10a820f039206841ae845f03ca242c6548cb3195a0d1c3c0490b801a006c73f80d883cb03ec9cc8211041e358466d81e51a45230607d800307fa23fc3248391863a4ff2121c31d051507961a3890a800722749a680fb001a006c00181e181b232da001c211042a0e2c47f8253269a174c0068213002a179400d83690da21b2c36d86d927fa504417d8b7307821ac42c181e103ca000c98a8242800708441078dbd000635f2121c067042208541c4818107161acc07d800d002a023c1c8922b0486522427284af0232149c3a687510aca3a143de85bf12a623049d0896692a708fc30ac8d31cbe266a121c97912a605cc4b740038c2a143c231843b197a000c1214cbd9aca3c6469341e183c232da44ed34d01f600341098015042a083c00d8cbd1ae6036498a8f55272a365444e83c103c234b41a388fb061a248244ec2111b0a100c9cc889d19d14e5600d800d01f64d3465e80d9262a0c72485c8bd01c2242244ec85105c6242a43fc8fb10fe052c44e48ff81f64d349d288d7272a003400d80d911ae084400a820f18be4c5457a88ff209a0e7c47d53a591de4d3407d800d00360c2c9ca80d913ca4c5419053958422083c6568257195d4de63359364a6d34f9437f40fd81fa31c21a7c34f07154d860459360a69b4d344825365a6a235bc1568d90a6a30acc1588d62a69b17842e9866b041e36fc1598d6aa62b0ff41ee8ec293cb084410789e51aed4c1e43d80b110fd088e03f822305154bde2738a14a5c313e424384c2a5ab13ac4d852cf822e1d542d852b98af610ec77685690a4d4436008800722194ace86086b0a54715d43c652a187da0c1c9798dfea5273034391865118394a062c884e924f7112c270501d8e4a167c80e5265a4f61d72923c3ed0792210442388490ea61dc43e081dd240603fc20751938ae24d5a41ac5711a8105be5df8835183a464c50484eb02de30341f5830724c9464e8c992472502298c8b58be7232e305c89c88390fd620d460e858b20e54a06923816f181a4a0460b929307422f9a940c835183a464c2c590730fee3a2c89c8be724e70f849e75265906a30740b78c0d0796464c20787bf0fd616ca930c4ed0b65494e0c2902ea48f2efc9238b1b106a30740b78c0d019a39cc060831d23e2177c610872124a31cb46cc45df8b4e177a923ce73248e03345045247972205bc606830d078e0fb49969193906a30740b7917b8e46303241ad23b184220d4504816f181a46545df41ef830207ba41ac83514c645ec60d9193163613d4807517b8afe45ea41ac8350e3605bc60691830e3e308241ac835247e305a91dc725230544362d08ad701da07fa41ac57f106a44342d08b1a906b15fc8c78be7227245ec60d84fd106a1f7441786a10aea16643cf849909ea21ac0668149097a10c428c517b8b3a4432605d3d31e0635020b7c16f229228220b7cc0b183a13ac0b78b1b181630742c7917b23fa1fd47428dff177d302e3958c0aa42b1d5408b4de39bc644e28bdc71b18170f748a48419141205bc58d840118422efc07080f701ea4a8a0b7cab312921c2460e917b02de1fd441e8bbf0e4e2d14610470987ba15fc8528c0b03cd05be90a8c1707ba160c0f3816f1db625240608709183615c46fb5215a42a0f744a4850f04363e4c3848c1b244f1624839521587ba398c92d917b182e306c90a85890fee41ca8bdc3ff22f5485674583dd1cc6305c89c904d17cd47f62b885b0a3ef00640098f5488f3139c225847898173fa4007925c86870d0c605511b8796446c20751ef879202c49509446a33f16342b7871d10bd0b468cf82d1246547ae2258538a3c3167c39484010e2947563a98e8b1869325e0a48c968a5314a48f58524a39b1b24373519d8cf23cb28cac30726a125f64be87b89a3f1c7c68f519383da06f429881b5231306146a34bed97da335a759c7531d16402475986f0a30715fc8b847df8aee05443ef507d830a3cba168c7dd0ed90b1616282d10781207e83e86850eea207c35f516d8b3e03da8b0c08100f2008a007c09f0076003a8a0c20322630ed40f4512f96d61c8c5af511186c6415c2964fa18d963e82867c05d08b51a36346851b0d6142b625f8f8b1ad1422e36586e6a0e715bc2d74005a01200148fd502d89fa162429c500b8b3a402a80ec57d09ea1702800c193033a0322747c58f27ae16b2007c00f1d1d3ffe007948a8e13003c3844fb3801e51827b3c00f28593d5600794169e9f003c9594f01801e45b277fc00f25a92cf60078b3c96e7003c5b94ee1801e4b8275bc00f27b53a1e00792f69d07003c98a4e75801e4c1a56bc00f15ad399600792809cab003c9294e53801e4442728c00f24c938d600790009c67003c8ea4e29801e)) (q (ReplayFast.packedGroup 6 0x12e40178da2805b23740bb802d0cf924fe36f93fc92671d4c285467d84aa090a016c255003e00340ba82530bc2176c108820f06d24ff436f86dd071e242422f867d12f234946c985311ac636546cb802d0c2e207a0bbc8dd042205dc9fe83b51266366436e8f2512920e6c446493384aa117a48ed365123a32e246ec255001a005400d896f27fa23747aa49298ae2221248ed351195a0abc65849098422085447dc4050715237636f845f1b31235e2c78f40915315c449948a18292518a44cc58d0e01222e05881d8911315c433b48858f7e220e3f58d40869f220c1a7888a91072284454892890a30fac79a480990a22582121c243123a24fc1d0888488bf244c48282ff12c1095610a820f04aa0ed422f835f110620249fe4883812e09541da845f042a083c1af82110dbe222243dc67901d2458a43ac58f1bfd117e04b8905126e0954200899d04aa0ff44a482550e36244c19283e7182a0b8e4208b4484ab2414171841507ba0f6412a845f041e08447a882530cbe176c2e9800d003e006c325848b091a12fc06c808702ea223449b88751161117e171825507b20f7404b88ef001a007c10793fd0dbe24dc458845f010a05d443a888c88bf22c4006820f00360364437887b0162117a43dc87b05660ac46f0487b99820abc6624875829634941578d2085c708441078c5f27f223ba12acec305c617842e9887510f617842e9821104aa19ac6c04875841e17842e9866b1add0b8e1ee83d911f60b8c46b88dd113217842e9820f0cd635bc9b2887485c70f741ec85e104220034107801b27fa025c44186df23da036408d8d911ade36046e68ce506920b8c48448fb8422083c47d828b11ad23ee108820f05160f741e18899012e15e42f085d3041e1c6c0a988391cda4de40ee48899ea223ba441c5e123da083c65c80971ade4d9436f88fb0692373243dc66b1b2121d61a48cea909717842ed85d30bca4b4a1a7c88302a221ea078c86501e2096639590f083cb13dc7bc40f190ca1cac07881b18b42326a078c86504b20d3c638800d0036219407883dd01b2007c12c8175002a083c0d88f991106212c9838cad068e32a2078c8650e5609640068213002a007c10a90a101e205d41e083ff03623e640f240f190ca1cac2e190a104b2176c0068015003e006c2bf90a910ea460c85b84af0b4206dc0f080f11df2436c0478c79294a352458b888898e3219439583db2142176c10985e5041e170c2be81e1216e451c36b8c71284a12d416a4c718bb6174c18890c89337033c16a48a9829622a24b7c96f111925e61088015003e08540d9913f036d25be1d0893692cf168478448ff89e23e9a43ac57f216e0964006801f0bca42d42e08ea50a1a129c2b5486584b2223449b83a112c121762f085db0cfe1c4212dc8bb12c1096612c887510ca217438d825b0b8523e6108820f18bd096612c887510ca217412dc0fb09e2176c2e98211001a005410780910c96320212cc5c30e4a3de412c887510ba2584458900f061e0f2c460840f0f723a1446688c12535096612c8725133a217443a82590e5625841e4830f07de103c3dd87531d1647ec0a9825b0156197c470c57d21dd096e42e88650ea603ec804814903aa003400a84f10121096643a85c30bb6174c108820f1aea361c12d825504b2372c6cc8ccf18e121d6477886590ca21d4470486591c22174432893725e21eec947891290cb219473988b090cb217447088f910ca4ff443a8211041e000c6cc8d771ac61b7c36e8d9523d2365a432c8651ee22172470c96110cb21742ed85d30bca1cac41185c510ca0a2437486e70d624acc8a8859f00061b5a432c72b0b8a217400a801f03a607544329255216e000c0dd485d90de238442e88ef11460c5c4b048e190de217412985db0ba6084410788ff010e192c7a8812b11c123fe12985db0ba608441078c810c9613dc470cf7912c12196006801f0af615fc0be485d90ba2334871886490bb217443783ed079621d420782fb114624dc1cf88ee914702149fc485d8f721eec742883d10b2217443ac71b11763e84432c9370726252242ec93708160e4c1cf92f110ba267439291831f42228a42ec211274248940c086b303a60e3c04288e090b30fb4108821510b20e4c42e887d10ca16540f9818107120e3c20286b311fe21d2258c57b228d0d3e1088015003e08541fe834f096107960f2888492a721bc0708912924320cc0e8490b8422003400a820f1fbe4ff2258c211042a12c247fc71f244923061f683ef11a522f632486e491771c7c4ce48a1829a053c45048ab9b4e371429a8d46910f408c6f2487d834214ba1c8c5a31d25079600f8177002a07940d8824307fe3b0a121c243072e0e4c443424391060e6c49041e5803e00340bb81750426085412183c103ca220c1cd892107fe22ac45e41e5803e00340ba8d1d072e0e4c44383ff072a21f4108820f06ea0de46988d35069234cc36d93fd062e079442542439a8e07044464177801a007c10a820f06be0d74356817683c313c42e1400381f617842e9800d002a0854107801b269a000c34c81e106be3d541ec80d9195a19ac65c8905055e0c7465841e1926e0784001869911fe4d3407d800d003e083c00d833b0722022c22f80d90b0a090c3c083b5121605ec21d90d08f03084410a86d10715090e07d800d0036) (q (ReplayFast.packedGroup 6 0x8460018125023e005400d8211194e0d3620984111d8508462f085db0006005433f8913062a24142e9866b0256047c09281e5003603a426888cd19a20ffc2098ec283cb08441078d6903ca0acc6518cc905da330a0f2ce4d1c020bb46884015802a07944ca857111de0d3438b89610796006c17d902b1f3623323b1c3cb0ec51c5e4b083cb00360bec4ce83ef0b2e07944ca871711621d8e863840e8e2f0054739831883cb258400a80030e2e441418c401592c2006c17d8015133a2c5c42487c1047d00563b18fbd0bc2176c001867f252a0c4c00a801f12121b240f281b68ec7244c4b0801b05f64a2c466434d80060844107811f18bd079600185e10bb6230433f8319252a1b740f2425b81e2463c38b41e5810a504200dc01b0e36000c2ed85d30422083c12d8317069a079432588ef1952320200dc71b000617842ed8015041e006c3b18317062a19fc7988f47120a168c07c896f07b223bc47c812b11a620ca3b1c71b0bca460c30a434d869a212a2f2c5e10bb6174c2f2876325a52166107821118f51d8e391896086e31c8c4a8434d8e3a2672174c58f25410aa641e8e850b36365c0f941778ae23bdc89c40ef87be380a001c00307ae0f544588e731209000e001899501de258438b8e73063a03be001899501de0f6407840ef800626544b7899d22fe21bc17d85e10bb6174c10885e507fa0ffc479894901de233442c891317be336c174836a800721bc108817712c20aa41ee8e731bc2000c4ce89490e3a0d34761841107fe4d9c46683751f590aa60bb89610ae221bc17d82110426085410788b105520dc418888ef12261d8c05582dd0cbe25bc4ce871d0b1a0fe41a686f3047620bc4a4883d07fa4da23b1d1fb0ec61d4445d4371916221bc006801b01b22414058896f1d862674208871d197d0aa6458817712c221bc2f085d304220034107801b07b20f6c49b866b01b2000c4828893129202c43ae8325197232b465782a906e21eb26f0c3dd12dd05de2b8886f05f61c8c0bb83eb1225349e693835c9b9b13c47bc4d97a23e48926c9c1c318d536167418d8081fb33b407e8cbe9b03160c7138e8c8e23443c8c28710870b0e141c083c09ae7381c834824c8b8f04dc025872e83f3171c10040a580b21a2c07981f901490cd6362833507192f960248be48f0b1b8c3c286e881bb13c406e4d6f83fe07f42af91309acb002c00381b69ac30c4c88a4d35a09e142a698c5a31a61228e27588a29a670f6495e48fd8e4e23f22f5c5eb1f9d34c60d093ea92131b2c4844d2d8af6450a693c0352415348600591f699d70ff47924ce58b365142566c16f159933663928fa08ef317fc3bc4ccf8cce4a32662c4831e2d06b61e981ac986b0f5c61a423d841208f21b5c3f106d5330666a92dc997b1644992467387e219ca659c5931ee9325e1f08f6698f31c7ca0e4b9d8b222e7256ec3f915b9315e38f8f2a975b0fe45d645f98b4e5022116c5f904592d0e1fe8eee8d2f0cd434b49e5878e4cba4cdc4010e4e46623ead301232d154e1f585530aae137c3ce87d5075a49fa3c0c3010f01262e99f905711d1254e1f68b42820f241408382fb07b6084c10782d501ae254a4b7c213042a10041e0495385f6084c10783db05aa02aca12865f11c710e44584107920a25840838913060e21ba083c2fb041e084c21588e307be041a490c8b112de041e49b83930e2e2654083894888570f8c215491fa4060b9c8b948fb8cf2374a479ccb31b81238e109820f13350b9645a8c5719ce0b9466d48dd8422083c4f2826704ba3582469c219126d23062f085db11c51c3e42c8cdc82030f241f6858f12be103c080870e84fb0f2413e48bb89d64cea451c30101ca247a449c8b1238e241242cc95311991ece1f7872128711e0643a80e11d75185638b8960869b08441098215211a361a083c937074222ec49b88b10422041c1a6887d0f66224a1a6c4050f01041e1088215020e1b2c47d410791761c8c4588573126e1c5c1e488c12882500446e889311a60d3420792f1073e0bec3b587f711e607d42d888a3020e21621a6c8d32882230439185730792083c3dc87bb0f7e3a143a98e8b0fd618540fa8e61069a16c40c080db0292139449048dd926e22c445d87b38e4650043d986b304224bc41c7876b0302397c46648bb8e4624dc45888bb080623744c586b30742224ca0087b298e31fdc91c498b842208541c548dd8806084410a93629177084410a922a91431b2c37148658d32228242ec5790792103c63886768e2f1c5c458840b10ca167442e840b11760f7c22f898a917722ec46e498b841e31e44ce485d8e4a1b2442e496f87be237238bc96f0e4a167c4588c9713161c5c659c5e10bb619fa4c5c40b10ca1c942cf915b076a262a654c12b0b85262e107821506ba0524804875d1d0a252446692791315325e4b785db0e4a3d1c2f0867e98f31c7c2bc941d047e31c634c87bb192e0d8a4b7c99d12de22c258bcb45122525e627a88e092df1c7c2058865041e23741ef896f0d320d8c0a490090ea61eec22f823e92df102c432871f11ba0f7c2bc845f2839237610a820f10ff0d7ca46835c8cfb15f47b7434f8b4244d20bbc885081d00be7ca857b217900b612a802d114620246c6402d91ba003400f820f02ee05d40168d751b3234bc43f834f055a0abc2878cbf1ba2) (ReplayFast.packedGroup 6 0x12c44ac47cf91fe22544c28c97116e15ec39590c124aa161c46a857912121f3c48c4c978b3e4302537c427084610942c884db237e14da4a4c427084629ba44ac8ff192e22548bc8988912b1cac347857f03ae108c21291830b7e170c49e88950b0e13944a487e70e7a13740748918992f23fc64f9179132123fe6568c731ef21cac46783fb09ca23fc64b4cad98e632a639581b0994f45cc2689202993f042c64f896299471cac1034c9f8b3a327c38d8c9a993f1cac2ce84211b4616fc25585c2992f43c44384c738216258a5f9c10b0e56258a3f1c42708461f8a2fcd02b212217e258bc0eb042a21aa432ce8b0ea640244328ea292eb16747db467d8486008c2228526821719f408289750216003627a8fd50019042e80e857d09ea170c38d81051f4e3dbc2de8587133e22cc1f78423131a233c2bc8c610216369c4a581811e2243741c749758cfa223c1a784f50afa25d2515c18f24f2107c29c49759f4e263451588ce925b4f3c56b83e1125919f64388975119e16842be8425228e3dbc2df899f09ca1c6c33e4975820a25d41f684e911fd2c4608f81d295af108421391390d423d6256ac8210a961b347d848ff81c623fa55ec6b30a6d29be484908494b741bc28a4a2b8b2a252420f943c8fa31c947a3467d8fa22452082c4f10209110622091d0820b041433e88ce933b0cb48c54995865a45d2482c43b120a1a6493a86ed0cbe3aac7a247e392121f8c29c495b8d321bcc32f9274927b235438488b6925716842bf85c091ff108c21285991d2e07d2082c4f1020a170a3b3c595084e109495187668217109c212855d0ee607ca082c5990e56042c39288ff020a22ca3d0c089162104164b18427084a1e849518105127a218c9e783e1074224aa082c1ed12c61e842128427254603ec082493d874224f23d0c3ed0ed607cc0e1842108461e8249ed271127123fe38d8427084a15e41eb879f0f1a1d74417876b201243543788f410d3223fc0e093a103e60fb44b448ff829223fc9d0893d114a253a47fc421084606fc3d0cd9f1b4e11fc63547678fc62522289c57d1e11042e447810b0ece256c459918f0f42166428947a191fe25fa289c421084e10942ba87a10fba144c350893892b7256c4c64767911e26541f68579084e10942cc855d0ee61d9c0fa91fb01b602ac4ce84f7010e04ba4cec579084e10942cc855d07da1dcc94d8870932b13c47bc896292df021c0e848ff8afe23fa4b0c6992621256e21084231b4e367c23d8fa88217223c08585950842109c21184250aba1e843b387dd0e7614e40c0895b039e22cc0a481650a2a2612085c10b0af215d44c2923f1165042e0f68575020b10842118da71b3e11ec23f8db118d6041421d8862820b042c0828cb71fe233824adc4210846369c6cf900908fe4dc24a8d0cb0f4125262138423030a14e23e7c59901d2108c21287cf09ba24fe27285c28aa703940718b0a875b03941f584eb0b16154c79b8d41075a452c3fa42bb865a0aec5168022926f327c1308e0e92433a1441e891e9227128c2908f229217234c2ab87d092131094213878c920b16048d48ea3029220e468290148ab344e46f488390ab223e63f5907291e750bc68448ef901235c405448e384ae3d9246ec5a108be0802116c643044239e411690d3053a1a9c0ba475f833247140e580eb01da090a1d7c3af05560a9c3af81dc85d31c8c1744141828215aa469c3f909d64672466c3eb060e3cda460c3c70f6522c602093d091271c94150488d911a224c515815114dd224e0a5814f15a9223655e8a5b029a2fca32ac11b15e91806300865502e9000e0018d8490df000c6c0400f8006003a42cc0032219212e00191609053000c800470980061c22404c0031051032600180c88e2f000c7ff470f80063eca30ac003192d179e0018efe8bcb000c77045e180063ada2edc0031d0d174e0018e8288bf000c73a442b80062b5a1a6c0031cc90ace0018e54855b000c728425b800638d212ac0031c65090e0018e28842b000c713421380063892108c0031ca5083e0018e2282eb000c2f340238006008a006c57d0b7a159c91f80cd224625e2001c00d0006237205bc679117d00b612e826718e500563649294801b0054477800d016e16a40164015802a0032078c3f91d31005600a8960816f02dc477800d02ea15fc00180f1231e242c0f2c4f51edd05d600a802d12b5041e32f911a805b00540018e730bca00b205bc003042600341078107085617842e9866b001a041c066800302ea36441078d63001a041c07d81d71962079401580b704390796001820f123905d600680030426083c083842b002a117a083c015020e39cc404410780064e64387401f89e604d200ac0031ce60952006c003001a095400a83db0156509432f88e3000642e2006c8b104b625844778003041e003400f8d991aea0794083401f8006085449f82410059003612d82110c2a003400f8175126e0ab4396890904850ab6697814b1119096e30a85e48423084412d8960842317944b088ef0006248401641e5855a0abc21c401ba85e379c1b140158006084c1078fdb04a9000e1a681e50006005418b88ef003621620f2c003002a0c542e985e10cd6241448985db0cfe006c107812b023e04940f28211069a1c5c2688e5b056637ca38bcd1b056633ea1a6c34d0029)))) (q (q (ReplayFast.packedGroup 6 0x25a461748c1861a2302515d2f10fed267e7718834932f1c8c6174989910a4a3a4b4c969189126161ff802092d325a44c2898914f126369768b551f920ce24c4c6fd1836009c1cb8bfc930b28744c0c97b0ae22f644698c4c92ff2f648dd8c4c92f71c74626496d89d6242a4b4ca1d12b225a453b8c2d004a0e845fd4969943a15c4598896d12b230ba4adc95b0de1005e2b8801692c71c8c494928e85d30f2c17441019a7a040407f810d279925666248a1d12b22cc44b48bd91ce6287443a876f0ea22ea418089631db925a65ec887515ca1dac3a991c721fa2ea24accb31189a1c744ac4963815622ea4aec1831d1d256649d8bd892a30604812494f8e4e2aca124d1770492017c81248dd930e50ec675403b8afe42940f3803b0806237404f8f849297036c8dc494985fe02da43fc3df04420cb443f49438442477a49ec3ef078e2d1417f8e769273507c79f493185fe4a2a496d3e91829248e1fd8e85107a4b2c3d6491987b2233e19690f3119d24562bc875d105e23440a94909877a2dda481c3b516ed233e3b58841244a4e843598181130d225639590a0884b10fc8e444238b0203242229014821718bc21141058216041444a8573084a233a477c90302e9233e48487f70ff922ce04281d08fcb1b444c347738d5a4c422aec3db19f9109e35688a48217225438e810b133d10962c5889486ff098c1bf44239df2118402e8f5c8217109448c889512c6266c4c685890aba1acc21188cf02161f92211c8950b12109c21188b28abb225448c8963133626342c484250e3648bc47788ce884b1c6c08288950ae6109c212894b22b61c1c2c3855d0ee6233c79f891492331c8c44a490f8d9a1b0c0ba46d3880a1b4c38c49038a0e4b6a464c19b07211f960828579084e108c21287e488430ffc2d284210819231e27993c49167063c93c841f883e14fa069c0c101a6008a438c43b09e61bb425e44418b0606ac12a8215088114667ab851890d3212c8c880228bc7398c8cb83b7076a031405c85e28f9f21ac06685851faa05543e7486782c6419c8b58809033e01c40e647e789ce16c2051c5a50a02160c0ff9141014609522d9c29701e1041608288950e3a15c42c687e68843003c1004105916610844cf88c7020a16cc4cb88690e4615c443388cf10e21c8c7de88d503560d3449c89511309219e464886711aa24b44bf45b3912a2634364890f252a19b427585b30fea3ba4481490f90d2233a437c1ab0c56174c24f886e9207108c212858b09b516ce39185b2920314240d2815b203d23fe3f58834918f26344cd896290d3163c4a44421884222ca431c7f711fd21860c9819d1011178e98f884d085607f229bc84d1add108629b81050b0a108491f91491d5a178c2c88981129e24c23e7c1e9076a21340fe9141032e1f3c215484d81da213242dd1c50e2e213607580228bc716242b8890310d1108629b85e30b12108421284270ae21e343fb868f116e258a3f1c1651cc63f544b444218bc61f8c2108863109a413442d89510e361c8c55988608843178c2c487e30b0a10844638e731faa24044a489591db603042158fbd131224648dd890e8843178c2c48585209a25242b8894f0842109c4919027029214542758ffa9207109c212893c8fc71f8c2f148ef884e108c51548cba61a1fd23f1c5890b0a15c43f1818f209a109421385710f1a1fdc45b85af0e3621a41ee90a1204e250c0a488ee90d325644a789228bc70414434859112f6232c2f18981129e413449845e3820a178c3478f0512ba240c4c8c30d07da4c5c125497b820a21a42f1904d1faa24c44a8898102ca398c4b4d197076e030498f842b00460ed499c81fc92a315d456b45e3820a178a4a7c421084e10942ba86a112a123fe27585ac91df108421384250ade296a447c42b1f7914de29b888e91871c5c201858303fa080c0d18567101223bc456471781da46da29bc8b3112a162447f8537030a1c5c4618949884e10942b8893d8e46410a461c18111863ef44b4871d0ae21f9e213842520851c5e8a48181030a24f42c48717204a233a38bc423084a036c4a4871710c613ac3f385b2929301742118da6927b108c46783ff03fa3ef448c871700ba369a48cc71d131123fe44a85890ae21f8a46ac767205522de2b887230b5d22b610a8fd690ef1cb404e47cf8ace23ba3b3c0ed162d14de08285370ece22b408287cf10d245249e7895d07c21c7c4c189308f9f15d40828421084e00943e789310fb2053c28a47678a6e15bc2c98427084a1c74821455180ae50d42a845378ece267c29b88ce8fcf1f3426e453790ee3d1c336922f0d66109c21184250b2214dc3f3873d2652138a43bc5750e3622542c4887720e52256082899690ef109c2129040821706047de4105995a042c47f8bf314de31cc0828425112a25ec45b893d07ba4f3c43b80e30c7242844a7489594de2464639410b91fe2fcc64f810b1a7e2642085cc7311fe225446a8595195e063c4a783fd0302042c2bb8bf321420edc4a4838c995f042c2bb87e291ab1654085857718e625248f0489591fe29bc63988d514de31cc0858423084a497444a8fe891ab235448ccf3312324782656cc9f1319325e395893e94df13947bc8c7292931acc4a449198cda1acc53748958302036c8e047cf884e10942c9879e82171f3c08588ff12d2) (q (ReplayFast.packedGroup 6 0x126c26f44e1847e516c18786491699137e5fc910714bd126e29886f70d9240ac94a8dc501b619b434284df09c2126c30d86ba9103249c8838880941b39cc56149bd83361b2494a89b58a9e19b422484e0905b39cc4169457136a28344fd89bd09ce162c2d887f70ea64ef450783cf0b0247524dac82d25ee39cc41689b528ae163c2d887f51d0a397c3fb8753279a396c97880e9136d396e0c089b91cc205240e081cf135126d6739882d140226d4a2b8b1f8b1626ee51585b0936b26e44da839313752c3e58f8b0f277a2a2a72ac5730ade2b3a416c4eb105938066058b1e905b20b42d484f901ea396a15ac49f04aa0ad43668e009b7730ac5f893bd15a5319627c8db095ab066c2d28ad4965f0c1c5e9482d89d616a427c882d0e5a36ea416d1cb113620b46d84b1582f2268c6974a1ba5e21daa4e1c9c3143528e65978b150ab228e24e1c9c315d6280a3e3cc651caa119c3e34e559b5211d46334c659b3636842378c64939b01fc18f49c98d921cb24dfc6c91ca926b64da89c915d6273249bc9370186008a4d1c9a3137e26b40a589fc905b13b44164e7986064a2a73bc29d05b539d681783ed07ee27ba738c0e9234939961f181e69cc7163c9e54e5b8aa6337a72ac54f1ca74a548488f5c9a03154c6804e51860e295a726c6410dc938d6a228f1110f938ce2b0906a9be70efc93446678cd2199c0ba49379be6008a3d7d1030f5d09d613a89369c531b641b04e2387de0fe49274a659c4629941c98a5e9c4f190432281749c4b141c2a64e2387360e845f44559829e1562707d1d7199d380628085d3121e110ca344df39c0e3ce26f3c5630151379614e82dc9bc70e4c5664d75833e35d2582c96d1609378602b93369197163c46585b09bab162c79a47b387961eca6d1c3bd19aa381a6cbc30716153646280858122252b7611d8adc9b0b03dc6674d8183a6015c2a74d75832a008a6b8c71d167135be0ca8155039d34f66f18a229a37381c1e04cc38e3a288a65fc71d150125961f18964991719e47488b448e83163c3a088749887004c003817a987700d4a3e4ae789e210ec248410f8ae64d5a07fcae7277a310a032c0ff00ca0bec4118c3a821b15e438f9247244903fe50e806501fe2f641808ba881ff312407f8c3b07b6019417d90e712f503fe7398c3b00ca287465f83db05f62b9459880ff21ce313207fc58f0ae20fec08791fb021a03fc6454cbf85f64fba0fcc19102aa07e261dc065143a2f641838c2e94b708ec179497f879e07724b4c0530375256601c81d492531b8c6ed86e88e93197c973406592521d24494857d0b8e01923a4c57d143a451c3a445c78e56495214ac3b5260101960328c2f0b8e287452d87b9107a32c45ec406592b224a40328a1d0b3e25fc38d8c2f079633645ec8ae512d2306c2bc857d185a442c92a8c3b09ca2cc465f85530b321dac3f88bfb246e1d4c5d480ab00da076c5b4814907260dac5fe829507be088499f82dd06ba12949bd497f925230bc1e58a1d0e4a33644b4840f0f723a142be9255197d25664ac897f15af171c617497f92b224a40328a1d15ae25fc5d44ad7943a30bc52d87bd0ea2330c2bf8e71015608447b7819709ca37548094959a47624a64ac8c49185e019456b8a1d1252346c50e49298e4624a452d4d2b887e12fa68dc5a71d3e34ac4b4c3eb12d12c8e1f18b2295af28741e5872315ae346a40ac8151f9d34ae39183cb1a3724a42074d1181a63b72668ccd1067126062c28edd1faa409c0608155085643fc06947359d9244e22e4c7350b910a6639a82988c1f1d4c74045eb8c1e17aa3b4c7691e7d25664c089588f5f417426147338e661eba684c23b05e619cc33686b30e2534166ff8c879f82471a13ac275190d26064c08c4899fb197c160498180ca28744c083ff004e1c9c2d38fbd128e3cec7a3837303223fd490392ab2602173432c8009058205f472e844723410b1e15f82c7078133ee110828f19b71b7c1b14cd18bae1774664c67f252901960328a7899870f2c599840f19861ee240ec5f10d471a8c40e87b099873a1465f8b3387de0fb45994cbfa5362cc2332c665102b20543d74cb9968a2b9a657c06b25b1019603288cd17b232bc2e38a1d251e1ee441e8cb1968a3132657ccd9195b0e6c60d44b787be12da2e3c71f1899041608285c6800b0414002423d820a08f2397c1050e5d1ebe08287ae8b9304142e447b1820a1ec2398c1050e611cd608287348d77041435d4b078536117a56bc3ed07d62c1a032ca7915ae01946174b3da00a06ca446ce85122901965728065119918a679f8bd880cb28744468749143a2234395857d0b3e3ccc8f09393185a3ebc314920721ba3f0c32d865900ca32b48fd406581ea287405580b10152130c5d4939308020f6ca0282dd0e22025482e804500ca2cf2446c72b0afa28742d0925d1fd234cc8b88059216a170407980f71b9e05e427880091a56023c446806b18dd32b63ae8e85166216646ff8f411775327e0c18c73829a517a616c57d09e2442a5fdce6923f52b5e56b8c2f119a45e450e8749966203d407b8dcf0e912fce9018bdba13e044a5aacebb240518be247862f200d2c5e1f0803a95af23343848c2e94df15e486a48cd919a312252dd28f047e2f6a4b4c3e91775233650e84eb12d21c8c1e58a1d0ae22f642c588cc92d3) (ReplayFast.packedGroup 6 0x13120d7c0a513361c6c02d840d07b6255410281a7010603dc36884110a5e40349a5805315ea4d3c2a682dd035e123454341af8c6a199a0d3c2050da20294206841100b6255438d899b01ee020c34591dd0c4e3f647cf8493034e06bc02289368d174d2c9bb8ccf1c4d0816052840d00b6266c9778205275e03dc97a848705960b249a780570d164b9c2a5855f0ace130a345c54f0c16333c4874487814a1c6c02d840d010625542a6854f0dba121a2a6c485090f154c960420580b64bbc052840d12aa1c6c2d4808326ee317c36e82cb05924ecc243848125ce3f4c2a4855f25c1020e275874080b72554052805b24b603d4188864901160a4c11282912806266c1ed80f701061154778941923f20ccc49b4083892612542578ccf095a243c16d854f26620654703405b814a0c444aa83db040a4394052805b010601ec1ed83110d161924483828d0442089407a8fc90b4a0ffc7038a530d2a1532429c4e51cc5016e1ed83110d161924148805b21ca241a102c9550c92029418883db21ca2b1c03d8083040a3b3413c8f0d120e1b942eb85cb126e4d4c09e84c5a7221ac2102c0a5133603dc4aa8ac7010601ec1ed831121ca1924129871b051a0884112820509d61314667890f0a9e1b9431a81810ba615c44298a38898b11fc24184c4840b0f6c2d283ff040a06945298e0721121b92563c3db0622439432482911de219241888493092a12bc08447fd9d0a1fd43fe4a8b98d209846bd468b882a43941ff868a95134b9c2a447418ae22bdc3a08b468a2334a46e185111b3d2a1e2758db094bf08849718eb8920f3bc47bd854e907f163c48388748beb20fc2fa4a3994722c145418a5e8d2b1a541e0485381c6214a541c96d1671297e58085591461294e487869325d928d61ed82bf2119189e8ee862725fe3f62506cef10dba189c571854e86a749949de40a5814a0d4c4e6c72314210d4e052835313931c8c4e44353814a1c6c492872306a5272638e8c36937b2f2443a8b24936b1fdc3a984df95a230a49258a6a814b02946e344b7a0e2211a080d0731dc6492a056c0e923c502960528101142102962d480ad0e5a272426f80a512aa226c833933101ea12da26fc0ad056a137a052c4eb020202941a9c0f512ae3382052c5a91ce602b439685710b4627241ef91cb2056101c7de8a8d252a036c94c80a526023d2c1a982fb063e33ec03381170ea21fec6a0495781c6039458149558b5213ac6324945891e00e424a45eb88c60a8c6e98ccf1c4e17ac6e54943a7463d2a485c1af034e24da442c5a925ee4c820d0c87d03420a040e94101820216a4308c72d1b8d040605686c90202419c44d80f5096e067c6c044b787be24dc11580d502ce26840ea89cd05a9040605686c90b460f7c0808501056a1ab41c887331fda1f0c0af84b682031b242d180ad26e639cc0809457110a242c07a8611063e250c0c08e7527aa36324a1ce33234e153c2a690d908aa114c49b866701aa10fc973461188c6371419d82a304a608843248d6b1b7a17bc9538610921739cc05686c90b460404a2b83df239640ac2038fbd252a029494c9301077e3d2c485835312860c7a1a9c3bf07be0b5416d835320661b924a1c2211d7249ac17d810692170fa41f589ec910b0404416c5a925ee3192399c5010a9201847db43ad860e0c3c5a34101875a040226fc0ad0d5a14041ef85a91b223fb43e184df02be272439685a30722152403084b79c0e3c2c1c287ec856b169435685011fda1604a3487c30a3a383c15a43ad815a0eb42d484b70e5a137e05686ad0b524c442759320896f26742d286ad0a020f7c46483910d9240ac20392950a9218ac05293011f860efc6f984b689370fbc1f48b1c875b0eb4080c49b0ae604041e484df11022c2a26fc49b0ae622121d6c49b0ae635043fb88010f820f24056899d075a2f0420782fb060e0c3c4a18b46875b15cc6a088010f821fdc3a987f51dd2162c27583c90d92137c94a866d0e664e24728840f075a0fa45294733965e103c1d683e91771126e73985711a8220043e0849a8d3b0bec8d544e1860e2ad224dd28f156902b6416849b124e39cc05689c0893739cc056849b13822bac50c449b940202b641680ad128a26d42b98d410fee1d4ca2a8149272102b64a2849b1ce602b42c584eb0d3a15cc6a087f50fee3a147748753277a2c3c70080e325d230ac4298c070b460604270469d8b1613ac5678a8b0ade038c6058d411cc6214c56987f507e606042d18ee909c22b1a056ce73093625142c584eb054616a44da8573079e35043fa87f71dd21d4c7459455277a142c0ee895714ce02b426f8dbb12161bc434c869d0d3e0d143998c070da2225a399c3f512aa1eb433786750e6526d6739849b15a1251624d8bee91030c1c4a244e18daa26d49a3449b89d620b4739849b09c222042b981011a821fdc3a98e61277a142c1c98149272228d49068b18924f4c44a469390910315c42c593570b621fdc745934907261a6454486d1117a0e7c54144e18936138435dc5730c3728ac6a044e189360e4c8e58acc893739cc24d84e10ae6040458944e1a3262a1a24dca0d0ae635043fa8ee90b1620b424d84df0ae6350440087c109c2301226fd02b01b626f224dc5731a821fdc3a988010f823a2c3fa8ee90792162c9a4921f0d3217c427093111102))) (q (ReplayFast.packedGroup 6 0x3be14d80ef255136065fc8a8e9aff3ef48158d65041e078a15fc2bf134135ce5fc8b249a4f2fe44fa4d23964a2fe45e44d1b81d24f0268cc30717c134061e383c517111ec6196822106ba49f4120407381960c4c1108eb913420a6c2ed8073048a44b23a2c7450f612c1e583904884571acc1e593c30de101a6201832d0e860f7c97682ad20f2068c0d481811e4a094c03481c702920d741158d731fed33ee35c913699db2d144fa4cdf862e2db2632c1ff243604b233dc6b90cf5316e8618b4515551a8e35b86a297f30fdc92943af87de2fcc1e5912912460ebc0a94bf38f722454125452f8ae6163c1f685af0a5e40ba492c71b124a1072597c71d175d2c761848b4c96330fc411d9308962b03a40784b0fa1b2008a582c58d09412c0638e8be095c70604a2f4ac789d620fa3b2c76523452a2e1fc9100913f0fe444f4a8787b62a0e18a90e494a703948d54a438cf22ce251ec4fb0f3d016e1eb805a94730c5c73d49dd86022eba4eacab50cf22bb24a6d465177d14be0e0894c837314bc0dc46278c4e2832438c58110e12226391888888a7114c176c0fb05d9274627592f686af0d5c9ba40dd8876037220ec9c90839126e1f6849a8d1b00f4032455188fe154232ac0510ca9181e303868c938b0f5c8ea49ad878e487239cc71d0e71268e3918d1892ab09b478f490b81b603c2480c3eb07de0fb4586488587d60fb4585482d8296517a3d9c7410fed1e1e191838c8e830f7c052473785fe293a349c2fb014919761f582ff0495183e33c8c368a6f05345f540a38b06169405180c52281080e2d289010406031405c884d04ab09540ff42038b4a24040b6853704aa213410144a18f0e2d120b6c3e102da078a246c5710f65114e5e483011735080e10183bd1bce450221bd3730d5605d21c0c4a10cb90bb68f8830d16f109e60d587b684c30f447d241b993ee03a44e841a78fee02967458380807b2a1c05283db0372069c850925b04f200f407a80f713ea330c6768dd305da4bbc6c341a784c200f413c80a50372496c38d8a87086e03d42d482d71b22255497b84f915161d043bc81a684c300f413c80a50372496c38d8a87086e03d46c282d71ce6294c4fa882d04c24ddc1028079010228d449b813f280d10de4ea89dd12762712130ce2726e6098216bd3c725dd09864e1893b135906e616b826104f200f405283db133610dc0dc42d784c209e401e80a507b6266c85080f719864bbc01e888505ae39cc58a93730cce123221bd1dd25de3f6482386d100be10da1c0d0fb0c1d098613c803d04c21404416838123ba4bbc36891cb0c4e3f642a480f51216157c21d85eb09250e0601e80a5133609840dcc82d01ee06e416bc4530c8228f2130c0a5133609e41ed826121ca4bbc16b803d14a509863498279014a0f6c13091dd25de1b448e586271fb21b9407a92ff07021cdc2eb85cb087e1ac4249822b1a4d0986052899b01ee00f413c89db0d26333c739841104c23ff420689a3040a121436e8e270a9e4d2c7da49a3807a02941ed934f1472014c7cc89b084c34ddc7139373134605e4691826118b51a4e01e882c89731a4c68d4279814a171413c80a506220f6c16bc41507fe03d213cc0a506220f6c8728a43014a0c441ed8ac715063bc413c8281082a0ef416a82d7097212d42474ac7948602945418ef106220f6c5068415092a124c1de84af23fd2a1e4cd80a495070294188803d07b6439c529c0f705ca27d2521c0a5062200f41ed8415080216a497b84f901ee27d46db8cdf05ce362a51ec6cd0c6928e615f9375210e4c4461d4955a72205a40ac8869002224da487c55f1f75234e64191dd092915367e1854c8f5f168c9a347419ec635ea39bd1dd25de242c2a7468ba5ce51a2322c22113423ae2054c29b015117ae01c80350a4d153673b867e8a97014c02b90f48a5f038c0728b0c84c7387c1318df4898b1c7461f425f9b7a35f412f8d8c891b17ac6e844878e3a311a01ec03d01ea121a19bc3371ad1121e2a98ce0866f09ac39b42b581ea154c67642358e3a2dba102c20504c64dba102cd6d04ae35fa0dcd311199e174a0d7c0e5175900f605283ff007a3baa02dc3d1158500f601e805b01e9044e0a98a8e80b702941ff8ec7007a016c052811300a203d494c925b0119069e6d982631af5044e0528411007a016c4aa871b1ce6266c07b80f52532169492d91cb040215c49778ccf0226020c102937718be191471393730469044e7cb82b51e95020e0dc8c6a807b016c4aa80a50e36266c0d380f7007a333c0d7925b278e01e404092ef126e1424833819501061b7c36e83371c4d020e04180671ea2440c82e857109d6121c241854b0abe159c2c387af0b6202ac3fd87510aa6044a243c4bf01563404182855316162fcc5f041af814a00f40d3805b0e360f6c87293af25de06bc04192f5090e4d3c02b854f0dba521a084ca83161500f6052899b01ee333c0d3805b12aa1c6c1ed90e525de10340418109190600f462f4205947a234c521403d807a4dcc71341af881a02920d3c05b12aa02940d393c725de06bc03c8081126e06540e78487027e28d20d7c05b034e4f1c97780a5081a104438d83db03aa020c9bb8c5f057e4dd445841a7814a016c4aa83db040a1b440d381af20a247743138055006a00dc7ec86e5049a0e042eb85cb06ba) (q (ReplayFast.packedGroup 6 0x2dac1e682970f160e8c3b341ad868a04a4132831505f62eac5ee8c4f1d322cd2094cc0104ca0d1418b831516d604a478e900520561c9c7a3908f06863ed463d4129868a45245748579062a0c5c1328b350252048c08f811d17ba0fdc17d872701b62dac5ee87a317560bdc32f8fb50e1a3cc48478c7a82530d1459a8317062a0bec0d684f302521c9c38941ad97ba0fdc1a2914915d215e45ee831517560a5c17d86e1015606b2370c345062e0c543d1899b1295099660083450dc2099418b831505f61c6c9fa83ff17562f745b583cd052e1e2c60e90a1076e4e2c64246e1980209941a283150e360ffc20c83c3062e3d1c33682fb17562f745b582970f161c1c60e4265868a0c5c18a82fb04ca036c3708c0127ea2eac59a8bdd16d6313c1e6829707ee2eb47d2878b21261acc3cd8c1d06461dc41fe8a9919c91b866008265023a048c1a29149062e0c5417d86e08e2b35a48ae90ac8dc3100406d871b17561e8c59a8bdd16d62ba41e682970af20fdc17b865f0e1a3cc438a866d0f161b2c60e4265868a0c5c18a82fb04ca1c6c9fa80f717561e8c59a8bdd189e0a5c0748bad19ee1acc85890ab0dc1099660083450e360c5c18a82fb04ca13cc094871389ca2eac59a8bdd16d630f41e6829707ee03a42cc87130cda1e2c7c68c1d0f363d0c3e9927b18911c4e61e87a30e2645bc79885451892157c2b3844b1eb233c21a1cfc30b963b52132c34522921c6c18b831505f62eac3d18b3517ba2dac57483cd052e0fdc074857905ee197c3758fb519f209943c58f8d183a1e5c7a18791129602ac6db42659ad20c5c18a866d099a1c4c8b78cf10db625dc8ee8cf518aa099467742f7852e0f341a1878f0f2e0c947c682f718390d161a28c32947f1014365819327d9252e4bb812e86870f4474583428e1710ec3858f44868b0d14600470b893a12fc7c78870868b1c2c1a28313073e0e845a58a3f238a0664588476797562f7453e8c1d052e4bf44a58c4e868b1c2c3b383a1068a1f3c53e434597562f7432e87bb1d161d4c3dc83c517562f7457483eb052e3a8c1a290088e171d9c17d870b078a103c3dd8e8b22723bac1d08c45247e29f2775c3c50e16103c90c87ba98070e341db93ce8ecf300420e871b0ece1c1c9ef47678ece0c4c1e2841d0e360bec5d58b3517ba221414b8c03080a3baa3b3c39f225d1bbe8368ed481471d9c05142b78dde0ada80ac00b000e06ea807c5d311794016091902a9e3b047c815405980b23c7490b5001a89632427ffc06103653fee7f187050d613fde00492009fe304bc9bf8c809fd338fc68a84cf1c8d34ee69d81c519313d8609e8f609583230c3f48ac09fbf30cc7edcbdd06062daa7eccd651f2d3f5e0ce819304253f3e03e81d4921302149e445e5a386419c4264147885615842af820103fe0eec076884d0bca051a1bdc3fb052e19e4074875706f60be2154ce8512120aa4901824501b6032479c80229187164c4614fbb839602149cb491f90821dac48f4f19879a0a5c78c4fb59f164bea7d9c76b067e30527d8c33302b244224bbd05312ed09562d282549f5f132c7c64fa587f246327d0ca8b10813dee04281d29eeb0c5c8724f718a0214a27b3c4f324e93d8e32181749eb33e2c8ae84c29eaf021c279812e9e57036c84946d39fc61b4a625c59b18953c7e8ac8f8c95ab2b548e14f198cf232ca78bc0eb010a3c2e76681ca9e13100c9c5475f810a1d7a485ce9f238a161c485494b9d3e47142c3894a91f703dc47d4909877e242277fd19702ca21840e74eef862602147774c27880a309a770c31320563ef497e8a8d01da03ac0c88ee09ddf08b486b4eeb8d96147c8ad866d0b0e03a4849821706464b0a771c0710045094636e82509dc3088c0114719880a3c9483c935b0e3107be06d81ef03993b360ab816700453b260c09370841b0c4c322420b841608343d64ec78b3a328a761c0e501c628c275dc3d107ae289a75bc09f01f13ace38d90b69d630a5c17f91b89d570a5c17f8b158b362c5239bc73714d53a662cd8297162b19e458a437b86f6339274bc99b00c93a4e2d090c08fbf1a843ef4e9187ae3aca52fc2211d72297ca4689a094cf0fbc3ae875312424a0a1a2c3450f59296679f8a36945328a4533815114b13a3624b8625092128ee523823b147539d638491791ce93a1e09b80049d071b244494e8187de50048b983cb25e2103c3b5930e92eb06044ba4e778e3e29aa73aca37150224ec52b44c789fa131c8164df58e361c1a2edcdf50b59032e1f084070b4e032c7de8cd520564aa46b28f0116e6176c8418f471c524a520b6cfbd0e2e40ac0d1880902da21326c8c571243d1146393851f0cb63642227c44f08a2172272dc6cb252a4b943f645558b1a0fd435c8cfb0aaa48c26bfc3fb1afd380634c835699f7430c0c38cfa903b193c40e47b58e3634ca3a2c3f9289e1ed435a86b70e8937d629d87f49be71d740c387e11d69379e2a989f49ba3147c3f6935b10a9372e38e8aec9b77100436593e3214136de17e88309187061c35c8eb485671c5c46180eb056622b410a83b7018a202422f91089aff1ae483e42d187ee0b42632c6a11d612c1e4268c6486af0f7c201832d22564e8c1af92ed0e860d5c1568b0688a7114c8f940cb87c6032c6bf4d91a40e19fc3168cea9b17169c20392f92055) (ReplayFast.packedGroup 6 0x117c39184791f7a40ac075842b00fa2b0c0b081d488f3031c06880a308be4bf45f38479170e3b841cc8b4c88f3162c863865c88bf031c710840b0b521cb407b80c71ba619e4602442381da03ac98f824308462132051c7230146031c1f5857107962b0c739858b1e6a0bfc5c340a38e46031c06880a314ba11e41f5858b17fa48e43b187f70ff60bfc3a98e8b0f962e1c73088a91b22033c0a481c50d32197c936852d08be2fd2051c0c714ba031c05186c112962fda360c5a70a023c6c24e86c9002a19fc315854888f32ff48328bf68147031c7108479018e03441f580a318da2b145ff8e730b1215c41e58b8905fe3cd2051c0a323962992051c58d014624f45a288470fd641cc55f8e731705028e28080a323b22ae41cd8a2688f3031c71080c70d82301222fc43108f1031e06380d108be1c6439087bf880e169c3df4721839a1e3c5e08720987b2f6491c8bd58fea20f453bcbe121862efa390c0f70e4215cc20585a90e5a374c6e7858924721d8c3fb82fb0ea63a2c6c8865f11a24e9c5bc445f81a2031c22f8719a4e62ad222fc0c701a232143918bd50b4e1ab461e88550fda1b2c61387a3035218b438c80c90cfe0d9c32d8a7708bd32163908c8517ab2f543fb875314ae4e245e94c858d5a102c4e485a918e31cb43c24c558ae65262390c72117c130f652b839b177d2f562b994969697139c63148e786062a6a448c30314811e3e201832d238a06649c587171e2d031e06880c70b4e101c3c787bfa0563ef466a80eb1d9a3f3c215478f91221e3c7398a2f0f1e396c1cd8acc8f1f1c8c72d80cf133a1e3c3df92ad14c51efe3df830307362d5a3dfc7231e421efc3f5923919591e3e0678723133a239c52083030e461e3c79048e7802a169c36488310e46396c4a5839b182d032e0b680ca91231c8c93988e716960fac58888910b122b925a5c8e707d6080c1e585711baa2c4617f8aa691cf162c47386ad079215cc1f5840b16221cdc88d827d081e3cdc32f81490f761394a19875328523c9a5a4c4f312092c46356857307d61d8c2d782ff06061fdc1cd8b3f0ea60d9c5c8942710aa523c0d1845f01560ee453bc84d1e71258e27980ed109a032469548e787d6102c47387370ec5239e1e4857307d6040479a82ff174520c678d87730e661ede3db8fd28f47068c47345e5878e0bfc41840c7881627243d180d112c6051c2f28aed102a031c53b4afd98b632e254cc3df014a0b8a063c0bb018e10ac0e781d300e23b3253bc99d14c330841cc8b6e933b0c4c52f49638f4617944b18e7315d9258e2f287a312c62a04356835712ef0e6c61049639502311c4a5c58b02010a6e14d8f3891d71ab40afc50502be3fb245cc4cf20591e8e39187a28fd323a499f8ea1010a415a0a3cead22d6031405c81468bcb102c2d4872d11f507362f281670bca066c03e81cc8f47034493983eb0f461fa449e8aec8fd322e455447a387961e8c5d786c187d619e436047a385fe15cc1f58dd48d8315cc5b045df8d72430c3f486368bbb3ef40c8902b1136169c2c287e30bbe029c2b5850d0bae17743608cc88577228c5c340d1857603445da87230f46205405f83df0d1a2ad45df83e911d60bec0528c7091d70f2c2b885891e6921765f08bbf096e430a40ac3df08060cb4475874325da0ab23d1c9f516f215c4391904d156a47bc1f783e917c248f45df479189d61232068c7910d1a03443d18a0081a31e4434683eb0576102c1ef80bf01a227344e088151cb6282447b8221267e217450c82fb034e489a47bc39913b5205620589cd07be00f434685a914461cb43e98a19244e1fdc34989a28fa71ab494890ed0dd21b8c19893b88f9b1fdc3498f3481a31e443d1868c817f058c8b5925f01a202fc2af842b03fe4ed40e547a387d60c1c3cbc4eb0fe51e464b18a0112c60f2c1f582bb08162734229840f209a27043c7c58b218d1e2e2b687cd25011c4e3f5856c8e1b196c123867e8b4b25b4602456d89d6333215dc71307961c8c2b885a9057629744d88a57133a394494783eb119a1fcc3dd87bf09ca13b474587eb14e2489c4ad8a7285771c4c39185710b5216944fa8bb5133a1e2c46685a70d96396c42a87ed0b1237dc38c8b790346017c3fb91b50fb63a2c55a8d9111523dfc1f085850576034c32f869917a615b489545a587961c8c2b885a907d61694500899d119a16246fb87f71e6a3a2c8f88e01115116961f587230ae216a4183928f0f721efc41e87950fd637dc38688cd0d1a267457e85a5170e301406d8c270cda3e323c5c7230ae216a4196899d119a37dc3fb87530fb63a2c6c888a9074a197c34c85f106ae1e2c1f78b7b169249bc5168ab71efe0f8430c85851a423d545ea912b01a615b624f84fd029215b4261478b8b120f2c39185711e6a50c4186923116c223dc35b86b50ecf193c40a47138e2626c44b18a568e271c8c2b8839b14122b345df928f1cde1efc5c887eb1bee1a32386c72316891b865308a7f0d7229da128d0e5076e0ffc0cc8251071919f61f992790ed61d4c3ab82a523f50d1638d870708390a4635c911685170a441458647257509460428feb0dba09441a28290870f0fdc8744345810a3dec0ea838728e50bde2c0867c84cb20a47d880c8825304a460041ad9f3a3d62094c345025206b49fa8265062e0c5417d8bab17ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c42c4867b27261c9c79d8f470d6619b40e2467b96fe46d455d44cb919a266c5f741c5838a29148d88a26838b16a446685890ae237dc3fa81c5236a2df40c384ca838b2a7c0e28ab88ca7253c5f742bb9f02310c5eb4275817e07f42d28a00845b0aec56141fd8e3a3012078d37d2049037e7a890531905032e63d90ab04e902fe06f80cb0f7e02fa077c10b1d8a4a5205fc0df004e03bc05180df019648f405f8a110ae22a341ef85a915a213ac072856d0ff61d4433d871b1e8e4a5c14e865303fa0c7c89782db01e21a020fec56d0ff61d441ef8221045a0bec0fe467b8ada1fbc3fb45f988964a045ce866d0ab62af494a40ef81be009c06580df0146169c203930501de2b42101c327000903be50888a31735032e06f80a301de0bd453585f907be3ef481580eb080e169c66a82030196396c6b281b71e024bb494b871b11d60bd43a245f985ea29ac17a85a7080e16a410180cb185e2b4433d86ad0b0217e438d83451e8e48bc71d8cc08bf30f5c2b992390fee1d4c74581db029249b42fc8573173630940a984e7089623446d290051b1119ee2d486c10e360d14995871284070bd42d482030e322b44492867a8e8b2b44617906518511c861ce8b5e8e33169c00a86c910611c4e2c48c0d09be37cc61446c19caa26d46fb467b929630a2332c229281514ee8fd815301561d22077c0ef05ea037a0e2c3f1038913563fa84cb89d6039429d41c586020a5c2c580e509d63e343ce879b0aae1c4a077c0df0b4e101c051902b1f7a335495580db1f924a647bb80a70e3607140db80ef0fda309c22982390cda0bcc3cd87eb076320d450841c5807a3c6c18e8453069a39547a58d2514d628440e286c0845b0884146877d206608b20fec5a7080e1b0445d806701560a3c3be911d2066379433f40f1860a284206fc0a301be03c43c781fd076219ec0cb819103020ffc73d831505f60f6420c871b1472496c0a387e915da15c46268c2107e216245d78b6f188e0a5c11d80c909961fd441785ab02a6139c32f8c3f12c63d5a265c4fd0b121e543f0879f05de135481643b187f2163433d818107fe39ec3c78a39062a0bec1ec84190e36496c3f484cb0dfe0ec442188450e761e6431b8665182d19ee1ff8e7b204a03ac076811f1e1519965d1867916322d921d8c58d07f21bfc42287991b9e306c5b4823b05e20bcc1d880db12a23dca265c3ff1cf60c543f4857107f20bec1ec84190e361e3c26586b9182e13f45828acd0cf22d1442088451722474c3cc8fae89970fe42c683ff1cf61e3c51c831507b2106438d925b1b9e1c04422879918362da458c8ba883fb30dc2d4872d03f9108635c8c0c86ff430c60641fd81ee19e44e48e5681e3028c06f81fd084203c4511837f102a4fc412480f107fe459492d80650b121c6c73d82fb07b22dbc610823b0ae616a407b84eb01ca35046bd92cf0fee13e403390f3199e4ddc1988e2686ff03c44518bae81e303c440a93f1049219941ff916524b6019473d82fb01ee0fe438d8a0913b619e45a286b90476210c4228c8b1c221e943cc80db0dba0bc48128e0d076206041bf40f18cca0ffc8b2871b1cf60bec92d8065063619ec2b9858913d2286414b84fd0cf22d140788841108e4a8c3f584cb0b5519961ff91650e3625b2210c0a3186e272433241fd83fa4134576904d07fe459438d925b00ca27042758b451e52108233dd33f05063a82210c58923f907f68268ad081bf028c0fe84210cf61ed438c8aed0cf61c642c583f907fe28e41ec84150cf22d144208845108e3a2c3cc87eb062a2a9c2b882fb052e0f547c682f10de62a6c06d865f0476037c81285ab159a157c2b381a90346139406484c08e33452433dd27315a110860fe80a308421c6c699867a8d8313ac07292150ad919ee05181fd13921082221c571113d108621084430ccb25b45084443986e10861ec8421150228bc17c89b100ca43341a68e73065e4b548dd8a490cf6291a210c3d90842110c86682f9069a01941978b4512da210c39d8acd08f3230c50c4443884225b44e0442187fe2bb40108edd05f602ac51184eb14a50cbe1ff8d83236d0be62c29027084207a20fec1fd0e3634cc4e441fd814607f423c429184720be20fec6c114d62a045a288450f322104745867907f20f641ff8415062a28e42b981d707ae1bc434c81fd07b229045278b192612298c11c832d114a250c2e841fd968a210474586f10d321bcc32f83f907b20ffc20a83151472162c332832f28e21f0c221884d25ae07f4191832d03021d5c14b8a4714760a4452546c18ae61b0444f8c368d8315cc44f858b0d82040462346c187b20ffc20a831514721ab42c585730b5e1fdc338ce8b0ea60f5c8fd90090de602ac0a4865f222119961ec83ff1472105418a832f0d5a10343e1884c88f3028c23c8cc308f232fc07288a309d61c6c2b989c9165e171404b82350ada0bec9ae447988f2288c1fc8679168a211c3f5858b0ae616a46fb90731e5a233450c877325ed11e62b98d410fee3a2c3a9896d114611e2296d29f059e3d1223cca81186e2ebc1eb91fb20121bc437980ab02921a6432f88a506ca30841ce8b6e88bf0fe414b83d30ae648e45b0944f0e721fd43fb88010ce21ae433187ad0ea625ac3a2813903b503462f88664818f13b48d740a3818e2ed406880c70146) (ReplayFast.packedGroup 6 0x15c408083d90d1a0b1c4678b0118c22efa163c68d18c20f641df82c70ca62abc1969290858f1a3c1638bb8877f0fec2c68680870b13b42d6410196162de40808be107ae075c2c78b010ae219c42d7844f177d0db62ec808702922b8c0e9432b82920efa184c2f503410a9642a87ed08a20e120d0c1cd065e0a941848bc906da186419583df0b521cb426a81a1177d18661848be1039a0cbc152830917920db430c9241156a16a4396832b037a44a44548d910d32197c3718eef0d663eb48708399273e06240c688d90eba001230cc32b07be00f42d4872d09ab1f4c5e941a1a6aa06849e3432b8656490429e8ab48873021432490d686570f2c2b8868d0656489c196853d1f361fdc74588a90d32090487b8a91061e26da1b6c309004e073419782a517922404586858d065e0db492082a915090db62c683cb065e271c3c882a90e720bec9ea8a850cbe48a44b24309839a009c19782a516162f241ef8309248210e41b68bbe887321540c08e5f09aa1daa1b6c3ed0ae20db49f38bd886db1b241b483ed0ae240bc0c0837906ea153c7788e0886571a341f683cb0ae2489c29e8f9b205e1fdc0c78e8b13da2aac454830f02c61a642178b4086131a342b883ed06d90aa61e583df0ae21f3445b42a5839a009c2d482a505521ab463842a98872073401382a505510a9e19683e102c645ac4308fba83170fb41e58571244e3e6c81787f50fee0c240c7818b1d160e9c4548d910f521a6c153832a85532f241f683cb0ae22f4c34982a917b21864913832d1f361fdc3a98e8b1152364434c90f716f2234455a42a987da0f2c2c7906710ce2ad4863840f16f20fb45f9830917c23a149cf8b471cbe2efc04281810552059c0e8469397c2114c4d14681a44e13f45b091e30fea19ee26b879e8ce3163c2b887390b5e1fd43fb89230ea60aac8fd44bb8ae2302a21cc02716150a96585858f17920fb4152933f11d21ab482b8439246a02148ed818103e63a145bc8bf3156910e61f6857108a60dc488d84e50cbe49d44e842a5961612ec5e483ed0ae20a945ec836d8c32504c42a42a59792219c4ca83ed0796163c5bc8ab5177e2fcc8638e850496397c1b687ad054e0a9421c44bb96162f241f683cb0ae2114c1b8840f2236222427287b90cbe1a647428e5f0302215425d861900c912ee364854f0dca469c71984c109764b14a264653956e31845554619a05e063c5df42c782c60f641fe832d16da0b1c81f45a5881a07d229ec3df0796163c2b885af1f361a4c3fb440d80963a1c0ed43bf87b207cc0fa818101b6072c7dd807100fa0efc79c8f00839b2ed4206853d0399157605f90f88a7b0bd4580440d839a009c52b82f5081a2c2a26ad48f1569113e3fb87f507b20ff4196948f16ee2ada206c57128ca163c2b885af0fea3a145f083fb24624e843598181130e2efa0e6c1cd065f1c8c5e442758a66245a0e6ca57004e07345858bc90a5e2ad20e6c027039a09d4585857107c2229c0ad86190b1e16bc3fa9465177e2f241d28be1168e0fec15442758b5239cc116c453063a49420e6c0270ae22c2c2c785af0fea3a144a688550302397c5e4414788a60c746c640bf9e0615b2051c10f144901a62b8890c804f028c05f8069045a2ed40a3878f039a2f240138b01187a2ad2116c0a3017e01a45da8bc9020208b440a802707fe459492d80650b121c6c42e422d93ea0ffc01391650e36496c03283d909d615cc2c491af0b622dec3fb84b7291e430c5b84101a09a2ad2034c0a3017e01a45da8bc914ae49cc17a83ff07b2105418a8ab50ae634cc38d8a3917c216340808bd30d5a19c462a4069817e2ed413a80bf081a295c58089f5045a0f64227803d0d1a0cbc3fa87f70ff220f43ed875b00d2523c53b4069956e15542b88aab00d20d5c54886ad0f622aba227cab50ae635043fb8753238e2de2116c3d9219a34cc17c822d00ca2f4c38d8bd5244d103617a8274865f2ad491c8bd884eb02fc0518bc8845b0cbc1a641c5848e3c9205fc22d0b4e101c0e2827519aa3ef40c880c9205603ac215807d017e113c3938f3b1fd63cc420d8097068640144b18fb51bb63fc45a64275845a113c2d381c5017e1c9c9c98feb14ba2f9c1ce8b4c845b113c05f81c50aba07f48a48c05045a036c2068bfd168a211c3f59239158508b65a28679108a20f43cc8b8707f23e3448a8ac2838b02fc500822d017e028c0e2871b27ee2fba0e2c22d038a02fc051827517de0f6c97e8fbd0322101c2d38cd52056362c94c83c109723342265c7272579078e59183e303f23a7c66a92af1b4612e40f183c1252a3f8c84b4275817e1692116c0bf140202fc13a822d0e36028c5598bee84eb09d40e280a3017e2fbc7de818124b601942d387271e763d1c359866d09d616242b884d50b5509d60e28275017e08b414ec98513020c6a13ac0bf01462fc48dd8b7e838b071405f8275089e0f6c2d393931e7a1c9c79d85a7080e4a5c14e898c838b02fc50080bf014609d40e28653080e1c6c8cc85a9119a2b0c5c385730b12471c3a98862889f02fc0518bee838b09d42d380bf0146194c0e289a913c2515c4fd89b910ae0a5c1e9899b27263cec50e89f90d66162491c83f1030e1fd43fb87570fc21d4c7458329064e14f4a238153015e02cc3308663089d071605f80a304ea194c2d385a90996)) (q (ReplayFast.packedGroup 6 0x2a6a430cadf15da2d14420885d9d1644e40134857819204b2171c2e3172a2a2c603483196222ad23fecb451569177e576845f831e177a06bc5710676035c41887fd015a162401380a50b5e20043e0865d1649035e41887fd067602b401380a501ae0bd48268a8f08be2ce2418c7fd0676009c57f47fd8ae21ff240ac903291d1ff619d8d1b01491fe6643930a881b20bc41c8e851cda07cc74281f5041610323f7d26d13a11d8e2c587628fa7163c2d787f51d0a40bc9d083f318310db6043889706da44f23e6cc0b175d1f2e6058aec8f7f126c207435989d6232a16fc35905bd09d62d787f51d0a0fec5b09231240609d49d047b5893a389a3d8c4e716c51ea62798f44888716a427c84428f3b3d6c5ae46158b0a3e4c30a47918676035a3b9d3b70fed1d262368e3c8e73158488c4721861a2cfa386c4eb13b51b5e7cf8a40844f089c5e646579aae14d471c45cf80aa023228ac133096a04b2221c9d11b6103be03080ee81af110c28a8cbf05ea035a2aac5cf0b961b5a28ac027017602b406b844305ea14542aa914907b228dc54088cf145d15562b88555146d145617a8a370a2a0ff419686570eba1fd49138a73084e3dfc0a49009145d145651b85890a2a3a142b887f525aa16c232bce8516ee4c2c4d945e19d8626922aac3f7065640ba28ad27910ea26aa221c0d707b2110c38d90a1004e035c056844305ea14c40da91891ae1137e38e8c208933250462e44518cae19aa221c0ad0176178406b802701761144152844316710a961ec82a488a3035c01380ad05ea2c6c2aa8b3881af02b42c480bb004e114406b871314d60fac24c82a9145d12de5398b4914e10a4e3248292893329ac1f58713146e15c417489b100d240bc448818f00e605ba06bc4b7089e0fdc391844f24661dac3a9818513921c6c06b8ad109be1ab48048149085e37443908c0c81af1f6c2278589219a035c2c2817f0ae2052474784e5185213f495185150932449a25bc4b71ce617842b88df710021f047908a8f05f61eca25bc5711ae5114605680bb004e114439b871314d60fac1e5840f0f723a1452c4451896e114422783f7030a48cc3b587530e46113c568857107ae076c747814909be1ab4936869b89ce3092228c57117f2114225bc4b70e1a1a6c4e485e08e1b1c34389c72314d51c3639b84b700d229aa34dc4b7219a178438687230d351c3638d83e11ba21fb4701870d0a3d1a6e1fb92330ee2075c5668c2917360f5483e829706de0eca2f0c57117f112de227857108a307346fb88010f823c845924417a4f2298a195c18f14c5069e7428386815b02ec01380ad0bc22cc41fb858f07b20cac3468315034e11445418e7b012e100438d8ae51836313425b87fd2489069e59884170e262b942b8868d062a163c1ec81a70b5d0cae01380bb015a1784598869b06561c6c8b2840112f50cae1fb858f0e2601942b88ba915ca0cac2d7469b804e02ec05685e116621a6c20bc0650e360f6453c871d189a100420b831716d237441ce8c1a8e274524032469b8e7201948a48ae48bc31a6c2f080ad01761c4c3a4871d0e36459420083d9012e0c547f5823521420fdc0748f3f0ede1e645d7837b18411d2601e858f209a266c6618dff165e1dac3a991c71b951c4e056869b0bc202ec389899b10ce1ce43a2c93b15d90cae3fb87530fea3a141e9944703b602ac19547138176178434d904d0ae21c4c39cc3f70b1e03a43fe81f48e2750fc4e0469b815a178438980bb0d3645244cd8cbf0b1e1ce479f87731d0a13143fa84e70ae216b239cc71d1b96311c79f8fc124951c4e056871301751c6617e88be8e27266c34d8cc30d8313ac2b8883e8d3715c468d469380fa3b8a340d36b1689194e2ec84f3010e007c0998619801e074a2f0c0ad0176009c2f045e58b1a139c25045e1933615c46b8889f16711146920868c86f70a5c17e915686132d144208845108e1e643b8837a824304c48758134815b02ec01380ad132e1c8c4e4844f0b1e1c6c8cc86c90b46381441885710cda0f9c1da8f430b523034614845106122b441eb8c9f14d6488c37386990c423f0c0748f3f0ed61dbc3a98e8b0f3247ec37a80ab09aa04845cd44d59e7e1dac3a988d1117d11464e4844f0e363814336845114d6219c01e8453117e2e6a228c71b139246643648f43181a15c41f385a912ba139c1ce8c251dae44ba227c723164904862a68eef05f6296c89740ad8176009c0568065185e2cc40908ae512622ea4067899d1cf22da2090c3cb0ae20fac8268a7928ca40bc0908c1b0302215462640ad804e02ec056844f0ae239c2227c0ad089e2a3c228858b218e19747908aff0606033c4ce8af688a315cc01e89cf1cde2bfa227c0ad07d63aa4596856f0796113c4338a370b163cd40e6830307362bdc0398b1a889f02b47548b2d0ade26244e743c781561792056cb250b1e02b456887fd1e7d0c2601e8309173502b659283f71d5230a42b780ac877f3b341b1436d905e20e47428e6d03e63b2480443098b1e28446828ad0858f139c59541cd964a0bfc57f41a189d6273a080c3c7254102ee0528bb4803f021c00f40a5839a009c0d0830902020f642b88b0117c2163458583fb058e490418a8ab5014a1dac3fb93a1240616c40c080db09ca073c0e9813106da021403880bb0bc10b1e5858be11602) (q (ReplayFast.packedGroup 6 0x7ec03280cb01ae16a494a83e5080e0d0c18e84531fc60d541e08f5d045a3f2494c83391f1244cc1c782c1048e127480743c183324eea1aac3c1173240ec160422d9ca613e470b8e1d0a6a353a100c5810ad6127c17b41fb835a07ec116925b00c907ee06587e3045a08042c481fb1d3e159c2b291c5033215cc0658581035a16a438781cf03a63e240a48051004e0b04a2a86030ea619ac3fb85d50b620d5404589d083f708042b981fa84cb15a467e4201845a032c1008581035a16a43878027159a066474f91c503a615942b38f8900a20b0432f86030cd617545768355011615c4132435586360934497426586aa099454e4355879a1bcc4178839107a1fac5a2871684934f841aa8efc840321442b9836903f716240d680cb01ae16a4116870f04021a648cd81fb0876114418d824906e61b7c7a8870d1dee3a8a228c08b0c920a3c778849283f708040d6822d07fe3d7c01385a901961c3c42885730b02035c27c89d110c207ec81281cf1f122ca20fdc70f233613e46b486a9079e10ac44f858108a212f40fd851a913f02ac1a381de8403214401381ad045a0ffc0658573113e08040e78565029251a421d89d11181227e01381ad045a0ffc7af85a901961c3c42885730a62065c44f843b24da05240e491c909ca23064309454913f160406b85a909f227443028d69069236e2430c5730b1246b2116c1ad0b5208b2428c1ad156a270457691bb154d114616084511e711c3e004800702d2111438785e709f200cc80b469582d2111429544239f7a40ac075842b00fa101c2d38cd50bcd06b60d68fbd205603ac215807d080e169c66a85e7019509462728132835b035c06581ad04a2108c60d86950196009c1288423189a0fe46e7889910822a2c5d446958196108c1288bd888470a74279842284cb179455042518d2a099406b80cb004e06b41e887cf04a2214406580d7035a21845a48c1290c315c42f2485181961f3c06b81ad004e0f44132869504a215c486188411d162a2c75186f30d32197c7b385e5173d0946298857104a2210474586f30de2197c34c8f670ebf179456c469581961f3c06b81ad004e0f44132869514ee15c442088471d161fac75186f30d32197c7b387178b121f9c5e746958b1214c42b882511082211c74587eb0de61bc432f86991ece1f9c556426581ae032c0d68c2101962f840138265175e0fc4192858907a215c414b8c150f5a1fdc4178ea30de61a6432f8f670fce30fa132c7cf15d906b62c08e9f238a1c5c0cc875f0ace03ac1328fb1035a008c121807d1d5d108e8de91c30776108a14ec50115a907a661085e51825032e065829d03d117761e58850856f0e4c0b7429d8f9e17720f4c89f10c2032c0f48695053a0adc27588cb0ae2230244fc1e9188d21860f4869514310ade5e191bb172907a634a80cb0b0a07a406582b70d2a019444f802709d6218244fc4fd004e161444f8793204d227e2d4883690c316340bb483781ee114c18e872d1c56208633c89f4856f1a540658585056e07a68e191bd1f920ed40f483c7a08a034a15bc2b7078d1e4e0a48de8878f162c032802709fa16140bb8de909d605248138a12856f019427e858b0b0a15bc06b840b1a02208474f8567004e21841f5889f283627ac14b91390d4205dc6f48347106e0adc27287930cbe0f1c260489f81ae3404a188f3490c3227c4fb48218ade20840bb84eb0726282a410c0d71a02280c5c48be9061a503a34ac7cf0197218406580d71042162434a80649043032c4308821004e233446188d9154615cc97887f7178d230e4f38a0f079a4bf450283251185233643080d7119a1a5634a902a919b009c1e28821019601942c488cd13ce2a8c5ba85730df70fac18386fa91b3032c41088cd943221768d88ade90432174430902b01ae1a560cd925b080e1b2400a89bf07ca20848418ffb0d2a22f4899486381ae2e1a42ec0cb00ca489c42e87f690c32334430886323622e8a465c96d16e9225e8d88ba490c721840658a188ecb0c941f8876484a32bf462d8ab08197094444b80cb10c60944614802725fa0e4c60b489795be218e1288863112e009c9de87530f764bf444d87f7244e232c617486384a223642b7902b01d63ef4215807d0322036c20385a719aa009c97e80c910c62ad246cc25111362b94128902b1f7a06440c0840725fa035c91387f50fc218dc3599295116f420c7f1833907ca0f02128c25110b7100c45b42e39d3e159c2af81990e2e216c064807d1f7212f2128c86105c6094446648cf80fa1092171c027119e30ac1718bc2919f009c6238393171624f45dc48cd95be21860138aeb10c1232e1c98bbb0cba2e32430c02710c2467c55b48c3a5fa281481580db0e4e025c7a382fb0cda357c4f848a981ae280244fc4eb02ed032e44b92fd151a3ef481580eb085601f406b87271fd6032c5b248979f7a40ac075842b00fa496c97e8a8d112e035c3938feb01962da244bc867004d094644b88a9188e227c5d182970cf2242c17d82fd04a22d9244fcc4724b6227c01348a9912e009c92d83ff115222de8e281991ef6074c9c5807d06662132454c1511152219c60d8ba91f4232c2454cdeb1899227e5d18c171e32310244bcbd3004e496c5ec886782a237aa431caa70b1644e441788390f2a1fac2d584e5026a0c5c56683f106f6) (ReplayFast.packedGroup 6 0x2bb43fb8e8b28921a64393878481ff03e414580f902aa163c06080cb01ae08bc18b808501fe0f0c7bd91450302052412d857303b61d743a98e850fee07c42d880db04a1096e06080f90d1e10b2117c15501820bf41178b630b1e2dbc2c084e704b508be17e81550182035c117884f07a615cc2c7850f037a30141fd8275081a2ff42c0822d18690bf607c80c10d1e0bf454d442d8ae22bb43af8ab485fb03e4060868f02aa2bb417e8ab482ab03e4060868f019605542908a8e82ab055407c828b8e4e371a0aac0f901821a3c0658a8f1692032c59580f901821a3c54785731672179458540ff9fd60c5c0428f7505163dec8a2805f02d205640dd8f0d141a172c21640c181822e8c07f856f018203e40aa894708861f344f4444382aa452407c41558182218c5758aa681ff180c060c5af0ce2110c07c8619128e0f7407f8c47002e16147ea8edd018213b40f38c3902aa21a442580d300ca074c630819d182d19c622180cb16591866221885d0b5f110c07f8a18888719c407c85af088603fc06b89470e1a1d1430c80648e8b1c3c25d8c048e1b03e4454870d143a18666b786188e1b37ac0a490308ce303e42d780ff0196273c4a38b3923762c2a30ccfd51dba030443445af81fe03e42d786710c32266c38780648c3316bc8d886190b5e15bc3e5467181ae46c456145af8c3203fc06b8a01079a16bc4e0461981ae032c5898aeb151d16be2b781510579110e07f84428b57038c940445f8c320752228c45116550a4e7bd914503020524a2f41fb862e0a4a07fc0f901fe266c0fd42bd8b1e1dcc2d741fb81f2452407c80ff05ae15c42d581fb062e02147bd8181032a067c064812d01b60af216bcfcb10fa51140438f1083f716ac2c781fb01fe15c433883fb05ae1c343e98a9708be2a4a386c0d704324fec8558d6a8ce316ac2c781fb0ae216bc3fb92f115d916ae0fd83cd01fe15c407c80cb0ce20c5c0428f7b032a067c064858b026a13942d587f71d161c32338c1fb01fe032c9e3843595ee0e5458d41fb81fe03e406b81fb0ce2094c18b808505163dec8a28653032a067c0be80c9008601047888cb71b3e35ac6c694a5086919c61ea93c7180a2b0c3388be68bbf177c56640ff81f2452407c87450efa03fc1fe87630b1e15c43d68aeb188e09d462047ad95be163c89c88f9107103fe2c780f90ae203fc3938feb0f5a1f4e51585ae8f5b2b341f98adf08bf0c941e69139105e1eb414b8395152103fe1e6858f0ae2117c57585af0fa6305c3fb818f0ce21d4c07f445f959a2bb456f845f15c91df63a280f901ae1df420087271fd610641db87d50fc71b2c28f8dbb071606743ac47d58e4e02ec1fb8feb080215c4975902f1b0e0dd45f3477d8e8a163c2b880d717fa09d460247638d961c9c28f8dbb1fd642840ce83b70eb20e2a3a2c0cb01ae2c4c5478b3110ce2cb2246c70f1851005e2c7801687731f041d8c453081d062e47f8838821f2cb43878b1281f3043c0c580f90761062e065810f03161fd474289bc8317043c07c8a10821f043c41a818a821f062c08780cb0fea3a149818afe8317043c07c89e8821f0ee44c8848d021e168c364818b0722140439981950401062e1dc83ed01f2035c5008a190d42114c444410f8772043c07c8065037a062c50c816508a60fb41b888890d321fba0c5c18b0e1f21e4913448d81f216a441b8a228773032c08780f9139e0c340d083b90e1e123459c85a3165a30441c88f1b088a127c6ba470f819603e44e7830d0342019444287f28773035c06580f9139e15bc5899139110620e20e6c4af0a4d03e6087923f01f215c42c580d71852217c5f7417782ee30a207cc10f279e0ee41e1886b02aa3f54066923f0b0a032c0e6858f07da15c438780db03ea398c74284e50f72103c17d801f026a01c489280f88e1f3ce4387802309ca01c479b82fb02590736065810f247e15c40e680d7165a2c4c35088850ced1c3e79c8ee3025d1c3606b86f1165a1a8458946a987f60fdc5e5460381962bfa19cc1931f61096e1fd85731e5a16c473187f50fee135c51e8e90845b1d743a9825b18c5043e116810f0c062b44087c22d06721aa406b810f14022bac50c810f0b1e15cc51585b109ca241497b46a981962bfc290d1b1139d0ce629083388c072e6c8d88a108a432a9c4c889c08a370c94611927885fb0a5c17e8b14845b146c2c7822d0a4215a62b985af0fea3a1479f8bc883a306740e84521845a2b4228dc0cb045a2c92281c93b16f1114661f893b179d092e2738bf4845b092c1f6822d0ae620c455a8939154d08b6116824b8196073454788850ec508b62c785af0fee092c978822c8497035c561824b170d0f961fb80e909ce398a1e0caeb17dd0e0e50d8f3e84970f242b983ed01ae1fd43fb88011d0a1d4c3e08e5f03b6092c0c0814911662c745c343558e8a2ad20e6c1cd16150ce60658a8e83f7032c0fd425b9d0a20f4653422d878a20c47cd41fb81ae2c4a0d6c52102f9032e0fd822d019606b42d485a7080e33547de81910402140c2b487271e762f9412d9301058108b606581ad03f6169c20387d5119207ec0d680cb045a0ce427289d1087618bc3be86db23ea49d219cc22d019606b40fd929509ca101c4e883431ebe4a7a123d2e71df908b60fd822d01ae0f940d68fbd080e0e0c92b422d835a)))) (q (q (ReplayFast.packedGroup 6 0x452438985a9083a0b4446a844f030a03342b8872317920fdc9198e8f0eda13943ad841502fe052415e81c7058a10ec0338e8c882b0e1c8a487130b52107416888d5089e06142b8872317920fdc74784e5019a1c2c15e42d1870e452438985a9083a1e44298871b082a113c2b8872317922fbc614814f0d420b4220acfbd0e0e21ac6b28f80870f0e1c8a489c8870f1c8c8a487cf089e413491f8c290ae22fbc27e886b02924f3c1da91490d422f2428b80e90fb23a141c392b5030205bc3658c02858b1ea421d849d0ba61bb215ecb250b121c6c34d8571184a3a3c2d6844b07e61fd49498ee90fc2147c29c866d0ab6136a159c251004e34d429880a5057a169c203898315be16041d082b315a10af612880271a6a2ad42c48aed168a21042b8898307a23a2c250875f058a2b7a128c251004d0ace37e8cc1093a1c9c94b425184a221ac0a48deb229202940eb8a7305660af2128c0a504a228ba1e0c841107a24b2171c0a514d50b6e0528a3685ab169c61342bd9bc629aa124c791004e28ca052c0c10492005c18a83db082a0eec1de83e7019e0b5416d82bd0b1e0b8c48480a509ca04c406d81f521e61daa052c0c1002e0c541ed914f082a0ef406782d505b60b8c48480a5150e02149528249057a0f9c2b98e6301ee22d2171c249057a030400b831507b610541de80cf05b60f9c2b98515026a036c42942bd8182005c18a83db082a0ef406782db0cbe0f9c8a792850492054c417883d0552226459c42a994862c2a13ec3c11851007e0678444802f005c00f82490b1e15a20f4c0bb15d62f4a05acc4702a23012023cc05073e2dba00bc01f07da09241e4858f0ae6005c07d8047002e092400f80c1016a0fb41e481e9010e0af20f4c0ed0ae60f941c18f3f17ea05de3a0876a820b139448280ed89ce2f3a05ac3ed0792163c2b980ec808f0bec13e840f0f721eec74287531cbe07d4a13809b0052011c05a40eda79a257c2d887f50fee3a143a98e5f284e398404d802923ce011e3a3896b0209007e00f82fb008e2c94124858b16160aa41248573286e0fac58540478182033c00f8313004e0cec0f482e309e640ac7de889b080e401478e80eb01da10ac02384250b161a6c0bb44f38b5203dc3968bc90c1e374a171c403238a4e2c091833305c5111604384f3087621c43d484bf1d1a1a9430041e9803e0304013833b019e07a48158fbd1136101c97e90051e3a03ac07684ab008e233c12480c106260bec22283eb04fa05445b28399182d11161248a2b049215cc38b844483d3092400f8027079e0bec42d8bc104fa103c0a887b9107a177c124801f05f6030442d8bc104fa052406788c703d1177e5e98b45188d16be1ef9290803f007c2d78b250b1603041248b0b0bbe0aa616385e5049203041548b128bcb2bac5a48b2c8bbf15cc2d885d90f662c4a2ecc573137516be060902b1f7a03ac07681910856084c03e813509ca009c1248573163d007e00f8b25003e09242b989011616290c5b08b38803f0304067801f03d22f2461b82490ae6179461241e9804e09242b9885b0ade0e4c0f4456f87262efa29dce2317960fc460742bd8ae60af4764902e8a4319e45e444ed804e2c4a255c42b242d1116585889b17b10aa61f582a8849309248a480c104922a1c1ed8315250a453c20a8a8f15da0eec2c7844500b612ac0428ab5062a033c6b0905b025a13945a2865f01b619e473e44ab818209245438acd07b60c548a79285151e10541dd844515860e5454d4445815a4a442ef8ade84930924221ce73018110e63b4913884932b44124843908862a3a1a0c57107da163c1e293cd270e16c417087f70eae3a2c1a0934888870f1455a85711e7e0f943b58ad91d1613cc221435586aa2a3a221c95b22722b7a21cc249087240ac7de889b01da03ac2158ae500fa1c3c2f38ade88732ad42d4872d11f62bb2162c4e512b509261248ac3017615c4060928b07ca0bec473843915b109260138a8e848f168c2808391032a067c100404782d2111434a8047048e092416243858ade0e1206fc25301bd10b62c98cfa86f71c4c53e4359a19a185217ec3f106f50be62bb938080d31c8c03442a78aea319214dc3ed0d510a2e92082a684eb0f7417c42658b1e312a12dc0bb1765005e1518016845f06f43c840ad867602b20aac0c30535029619d80a4819712ac48940c784a6234a060c0c1018e032c11780cb02aa031c2b9801701ae186c5c0422f887615cc6a085810fee1d4c745822e8197032c00b89e882ab030406580c70ae616040aa80650b161f9c4e287f682ab030406580c70ae616a491c87f71d161d4c2c083d723f61bcc74880f981560992065c0c10196163c0638573002e035c5a48b87173e4bc45a540cb8196005c57f40c7802e03e4060868f154d005e0aa80c70ae6030400b858f01fe16c43fb87531d16160421d822f8a763a4207fc4e51209031e0aa80c701f203042c7868f01fe2bb439384eb0ae216c43fb83591d160fcca248acd0d32228207fc1550976031e06080f9018e1a3c4e040c78182005c04385d903a60564279843b0e16124403080c8802f005c8d880ff142a055400b80ff0182035c2c780c7140208bc0328251945648e2117c5810ae627143fb92f70b61005e07c80c10d1e2b642b880f901fe05542c780c10d1e270427680170b62) (ReplayFast.packedGroup 6 0x3943c58c250876160470782c10a0a02ac06182d710960c142498649225d077602780ad0ae21c8c4e680bf137904ee38d813b0e0e013c8bd83251e8e19b427983cd015a114c3918bc907e20a5c795902a8277013c227813b22f6013c27980ad139a1c6c22981dd00ca381433681f1065d07761f98325009e49e41c9876b182a2f2209dc04f0e36147c336844f09e602b42298514809f077438d8707009e04eca0282fc84131bb4160413b809e1c6c0ee8707129e04ec1188337072e28bc1488a4e827702b44d88099872e2822027c71b03ba48bc35987071e8e169c4cd8401067602b42d484cb00ca0dcc04b83db1f7a40ac66a8a8d04a60d0c0c080ef1f8a4a640799297013219342e6823726c213e44e88d7b1b6a35a46d28cb5041217cc10e83470056013c30f87750e5e1cc419e834909fe04ec344423197222b344518bbe83e321d407083f71e3d07764a381dc822b045484f81f083bb07741ed90e7280a0a9c19d82c70462501421a9405054e13ac19f8b47072a2efa19fc573107d0b5e734897e858f0b1c54786c115690b1e2a986cb0e36147c19d82c71ff61b8a163d15b0d96147c17d908b0dc640cc31085d30cb60b1c16e80ab09d62fea163c55f0aca41744588526858b1dac9638a4e83bb02b44cd8065054e15c41e882c5058e2c6c5478aff03ba2c2a163c3d10ae2154c3608ab516f213ac5df87f1064a19f2162c0ad01ea154c365871b0a3e02b42d4908b0c420b1476b84f913a2343a162c31b11fa4bfc73542bd80a606ca153c947015a0a9ca0289db139e266c50e871b0b52515c4e089f5072a282428f915b0abe159c79f82d10ed628643a9897f211602ac81992e11e4d0a9e05689f5139e266c50e89e9052e0fdc1e6871b0a3628244fa89e9139e147c33688bf05f6025a148c3cf238e0a5c85d875c84330c445a141dd852e1d92091c5710ab903b61ff9094815b048c38d8feb0432077407680ad03f9092e6b583471a5108660ee8123046a45246e5824b197e142c3ae8e85073a137c0ee8219239635c479f8b008497077410c823505ae0b1a10cc0ed12f607760ee8123133603b43c88bfd01da048c4cd871b04323fac5b4421981da048c4cd81dd074629e20eec1230802266c076871b1fd6459420c83b704322da460d839517f9048e07681dd015a048a0eec72303b907ee34c922283bb16a40768997083a1c6c7a1917b03ba0e5c38941dd8e3616a420e80ed132e2f248cc83b5124a113c1238c29279e0d4c26d41238e462fba076c0ed02461e440fe80ed024632fc15e871b1fd6071e1d1823482ff2c4c5c38719169903b60ee82bd024605fc38d86fd0572147c8ad86cb0abe159c07680bb0f22162438d8ac314ba2c4c3778573030a0fdc0f98e8f0ed613945c3875311e21302076c17f057a048c0ee82910ae61c6c37e82b90d96147c377915b0ace1e442c4824b0a16052c48d876109ca1d6c4878f8b054e061447a83a3038e2d1c03381fb01d90a9e28587610fba162448d84e5058a0a9c94f8b2c84971c6c28f866d0dfa28dc52b824b149d0a4638d851f0cda0ae437e8ab5154e2a3c125c297117e0fdc79f80e905f61dbc7358799052107760918791067e2f9c19f80bb07e214c40918027036a1e4415e817f158615cc52e81871626235c747876b0ea60e24a02831721ce0f0c88381dd015613945fb870b04950e2605d84010e364bac4b88b4c868b2c6c5318acd07ee0614416433f857a048c38d8feb05f90cde1cb8a5685fb0bf453183a316ad0bf61cb83951481086620087e282471c740bf8123057a1c6c17e90a11fd60edc784915303fa35c46e5823516020ff45438589175e086425081810712429c6b542fd82461c6c15e8feb066e02ec013871b012e0c547f5817f046a372c6b881fd1316121c26f83f70ae6063c93c8f2f1d1e1dbc3b686b90f321cec5d788b905f90cde11a82c7872a137a091c2bd08021c6c7f58419076e1f8c15e871b024610048b28feb02fe08c41638bbf01760e545a342c78e36100420c83c3012e0c5417d91651fd606f416383f7066e2f9c49a8b87031e49e414b876b0eda1d4c3ab873b06d60c9c1b7863701ce001219bc33717220e5459f433787ee3cfc3b58753182a0cfc804423195862a6c1ca8acc824710048b28feb25fa106c9178f47151a40ac7de8123252e025c7fa811f03221734118896318be1ec2163c71b080245945898feb15ee10641db83950fc62c6a091c40122ca3fac29892fd0836009c9178f47151a40ac7de8423252e042c04b8ff5023e047409181911ff61734118871512c60cdc1a4891116c50b1651b82c712350af60bf84db057a1e4438985730b521c8c5e48bef072e23d46068345089d0af62d482c5068a113c3918bc91e7e1dac3b68e850e761fd40bf84db0ea640240a487230ae616242d682bd0d3606044b742c5858a113c8bd818f02fe136c2b983f31d1e49e43b6873b0ed60af63a9817f09b647ec05587230ae616a420e8589057a118c2638444858b16a420e871b245e3d1c8158fbd0d8e3f0c0c081910b52107438d8f470cda48bc359817f09b615cc06d8723058a258c34d45158e4622fc5e444458e4630942228c2889e71c8c5cd44db8e462b42250c3f703e63ecca2f4415945214dc1c3c14b029e2b3a168c4fd0fbd0b162c485da8217042c917417f870e)) (q (ReplayFast.packedGroup 6 0x43c00bc3a1002b005c05185a7009e03e412880ad15d629cc53c86c9002a0e4478d892703561eda07cc0170146101c01e833b017e013c7de902b015a03e4515812300ca1a3400a91cb034a22da091c04f15d615cc2c492610b6229c4272890514e503e600b89b0815b02b400bc0f90246013c05f80170316013c35d418b809e0304346870f0ae616240f140ff9376013c07f89d08247013c05f801701821a342b883c50b1200f44e086fb156903e605f810f07a215c402780170b52048c5088581106a1fdc3a98e8b1d2225fc07c86f28247013c00b80c1043a1a32087c0bf007a2b42051c04f0146029451b8571009e028c2c7810f15d628ac2d884e7009e029425b410f809e0294056c03d145d028e091804f0ae2028c34680c113624d5c05640a3824600f408780a3146d043e2c48571078a013c0c581a10b621fdc3a98e8b0de21bcc34c865f03d651544bf81490156043a0f5c03d151d062e2b8804f26ae1624027870f0ae2062c0f1ca2b0b62274407f8a18831700f44e040a3809e26c417480a2824702fc02782e3008302fc5928a110d822f2201ec041074200f2020c04f0246029401e80bf0082235473981f107d61cdc53986a1111101060278123014a01040c5800314f1062e0278123014a013c51b8a730872295a020c123008200f42b8804f014a28dc52b834107ca4a2c2728a710f422242091c03d0742048c2d3818b0b06078c03286c90a023c6c1c8801523ae21bc2a441e38246078c739803d03fa295c02785890ae217720c5c12303c607ac0278a73031644e20f5c12303c603bc01e4123807a39cc09183a1015906de1868afe8247013c060803d074207f496a837081df0e844d84041807a013c3878e73009e03041d08a72807b00f402080ef00071b242d185011e36152424e849f0e66000c10a862b27fe229a077c0bf009e00f4091855918510106027803d0b0a0334052833b017e07ac2d3840711aa3ef48158cd51ce621ac077813d1f0206dc791803500820b5436983430a1a258c72591d7200a19fc48e911d0f8e2e4a0f5c03d017e30bc05f804f014a29ac02785711a45048e02782e2807b048c2d381eb0d92005401e8f1b0722127c7e9844104f100f60f5803d017e0a420f5c123017e01942c48235080e169c02785a914222f242b883d1106a1fd43fb8ee90fc23a2c0f586f10de6309434c865f08764c0410441e3880e169c19d804f03c60302091c2a70246168c36485011e361ccc24f8215115a3f3477e4123817e01941608a11164a048c53542c1854e0ad60278f0501810a9e05f8235007a0a4602780c1185215645354235817e08740324231809e110a10ec04f0919086650c830d174507f64d8830d149d07e606d869c83d703942fc40bf817e06f43c881eb004e02ec2b8899b17fa013c5fc8b1283d707ac8a481f903fa266c57241fd809e02fc0f59149037a1e440a58727133607f43838fbd1fb234ba0fec99b017e142c3ae8e8503f218a459841f9809e02fc0f59149037a10042988d35130607e42d387270e0e3d1c7f592970cb233042c08a97072a2b220fcc0bf009e15c469a81eb2292013c6c08ab483d73a5c02780bf03d6009c69a87270e0e0e5c56641eb817e266c03281eb0e4e013c15a41eb8ae2013c69389ce817f43f405f410f809e02942d4833b14d2043a05fc0bf129e07c405f8027009e030406b8ebb149e28bc0f589b104a2266c53c41eb852e471c3ae90bb0e4e1c1c53140bf8e4e266c2c5804f0182035c05681f103fa0a5c0f583d514f2455405f8a5c83d7013c06080d714ba013c0608a2f015a07c40fe81eb0cda07e20fec04f0182293a0fccf3f111a22fa0f5c99b0a3e07aa0f8c04f0182295a0f5c04f018228bc0568a791436105a05fc3f70a360d12056c04f018228da027c0ad017e013c013844e815b07ac27580bf015a27320f5c0ad017e27340278571107e02ea05fc0bf0e3607ac0f88d331ae107c60f580ad198615c40278ac7017507ae17a80bf817e013c27640bf809e07f40f89405169a07ac05d830501c21c6c056899b00ca21d43b787990eda1e9405f82b9009e2f9a0f8c1f103d602b402781fd133601944a38ac30ff202ea0f8c04f170d07ae02780ad1401071e38d9152817f063c684404f809e02fc4e4414f829e2b7a05fc1f1009e1c6c65f80bf038e07ac5978219072e137a0f5c04f015a330c275804f017e1c6c0e38ab31ae20f7458083f7015a330c18088750ede1e64070829705de08e4151858f03e232fc2c288ed0f02019c03580ab098a07ac32481f9051d071e0f8804f038e32fa0fcd1cf266507c602780ad0e36330c05f83dd0d1e453404b8ab32142121c1f38d7109be2c042c7887501c21dbc74287990fea0e1426281f1165e17141ca823483e30bec151829706360bbc72e93330472473c9b040bf809e1c6c6e580ad19862c0405f92bd07b6228c59740bf809e35c42c78573015a330c58080bf1bfd07760718bdb25d104ee45d87550ad9042e18e845319b9013e02781dd0e361c1c085839322f5042e2d4804f02160dec0ee871b0e0e0e5c606410b867604ec0ee85a70e3648bc203870702160f8c66a8b2303f212e2085c04f015a04ec34689cd09b61c8c1688c2909d6013c5e485730e3607747a3866d245e1b1c2d380ad02761a3401e89cd0b52042c94b8fc30cb2) (q (ReplayFast.packedGroup 6 0x961f6802483a3000c43b4025800600920e6c3350d61009601293031d0a1ee44398b8522722e820d7c165232e35bc0e7819f01a506ae80081ab1c8a11cc71841ab88ee236a0d2c735244906866ba802310d2153c0e9845708b903fe00180fe83331a8428c418b8afe05940e6919682bb3bcc14741478d8a1a5a091c55b083d0276001809c809f000c5d54025a66a20ba00ac025231e00545da8025231e0054027870907ba45fc1fe8123162604ee43d8be6809f00942bf918f002a048c02792551ce61c6c50091bb170d013e739813b024600948c78015009e1c7c68f91bb15f104ee012918f002a2802091c0252476463c00a8c04804b000c00a810f004a02ea087c003180104260018024820b1654950410187262ee2051cbb721862f2a00ac1010146005487182b68203028c00a8709020a04040b28c28820b00542bf80a324aa1c6c27e8793020315fc2d08817052a079a07cc301052e06ba00ac0030146005420580f901ff21dc50f40f9a5fa0ada00ac0030146075c07c80bb10ee0274347871b002a2b3401390c310823a2c89c806881f3000c4a38c3281e3000c5b540a58b2644ea051c0a501462c2a060c71f1671028e05180c1060e029405f923b08160e7c1c980f1063a03d452180f7075503c61088af71d2a2c6a06bc7bb1d1644e459640c1814a273a05fc0031669029605280a31e0a102c0a340a587a2028c06080a5017e48ec06b871f17c1035e1e880a30182029405f83ed07264cb4205830f08a62d1c0b78e95042102fe1f685950816038418380bf01563c1c98e40a5815a028c060859507a20292060c0a3018203c406b89f481e31c7c51140d7818234f450c40c1800648ec50f40bf81c24a8418388af0e3624fa051c0d71616035c05180bf0b2a03041ee868f22f22f845e984fd0e5642842a9816f22c6063c35c92b50ed61db4951873b09a614fa06bc0a3017e035c0789179194645b407a855314863452078cb2501af028c05f80e107ee03041ee91790e564284739816f064a4ad43b58c1510f62eba060c0bf2476013c61b40a3939e27d405f83d114220f748bc872b214239cc511882101460a5c6598a08817f000c59a800317ba000c05f868f186502fe05d806900060fdc0708595013a1c6c27e9139105e3a140fb81810f26073a05dc003143d02b60018bdc814b000c04e871b2541028e43d89e280d3000c622404f9ce6114c18e86f701ea03dc2908d0712ae272c37b80f713de20848b3403d852e2eb2013c003189d005e0018c32802b066474f855f1db603c40e94003802a163400b8003007a009c02780690ae6142c3a987f70b6204140f44069814600f40138017072e000c5df806909d6005c0529149007a009c19d81bd015a0f740ae85851db6034c055804f236e07e48724069814a452403440a5802e000c0844017802e02940018a56814b013c06080a50d19028e0018ab4802f013c01e8251002e1624001802700d213ac2ec8ab480d3000c4fa4017800608c452b4015802e000e00180f7002a19e46e04015807a009c02780690ab20f4400a80fb0176028c3468065017e035c4cf850a81af15c4001804f106a2aa43fb87fb01ca0c047458751195e1bc44b08ada817f000c027889715c102ee00a80bb1ce63b7405585710006277409d4015817602fc027803d004e01a42ac8003037a0cec6238581002a03e40a591a90d32035c7b880ec81af000c6264015807a02fc02782b3002902fe00180bb2292288a05dc069007a009c1d080d6815b0ffc2c283dd1dba409c10d82ba8147000c0278d3515d901a6051803d004e15c4034804f018202943468589015a03fc07c40ad809e029401e80c1004e1a343878003188d01a603482b5014501a601e80270006013c1188a750e1e44e453d883b04ea1f04536865d1ce6294201ec003009e00f40528069015a02ec5868a310b1a040454285732366142a056c069009e00f405287911626040405f80ad07f201a4001804f055222644208933151d040601e804f014a1e440348b13017e01a401e83a122922c9205fc03d00d2013c16d40ad80d2000c59c4069817e02b405d858f009e0404087857300d1043e08780ad1569043e01e80ad020202ec1d091491791042605d83a117910406056804f007a029452b40bf802e02b6027893b009e00f40528791017e02b4080800318090406932850a817f02fc07cc00315d902fe027893b007a452402780a50f22000c05f80d7800630da05fc0ad07423012056c04f014a028e0018a8080d308b4285404180ee074201ec003009e00f408489cf007b013c01e84bb002e1b0401ec9f5009e24ec00a401780062f8200aca23000700540278027007a02943c88b13009e00f40528791002a02ec00b83eb0b1e01042978ac30ae20f2c5fc839b17fa2b343648003080a2fdc8398069234a40bc3f582e103021e1c1d94041809e029452e403d802a009c01e822f162600f41178040807b005405d801707d6009c027803d0492030434689cf1b2e1e5a01ec0150176005c17480150176005c01e8041009e39cc29e89c08083005c00a80bb05d2280201ec58f009e035c0608a45020226a200bc015017e013c00b80a50f222fba00bc015004e010200ac017002a028c0a5804f1a6a06f401e833b017e46a434c80ad0b0230bc2808529072102b6027827c8147) (ReplayFast.packedGroup 6 0x8ac08642d785822804087859f05b6202c3b6873b0ede1cf4087859f09e22fd407182d70cda0a8468186b3264e2f9a16dc2c1140204ec9818bee85af1dbc39e85aa858f1c7c10b42c1a1e2043a09dc10f02760964500400380061b8215dc00327e90ade0018fde8253000c09442b580062932159c003140d0a9e00189f2852b000c52a42918006264a13ec00309dd09ee0018bbc84f3000c60f42658006285a128c00317a109260018c48848f000c5c24235800627fa118c00314fd08be0018a7c845b000c5c7422380062e8210ec003135d08560018c1c83d7000c510413b8006300409d8c050e5234fa09dc17f15860fec0f58a5d042a2ff410e802525361dac3a9926f170e0f6c09d421d97ee2ed40bf8ac3042a2ff40f88bdf01c21dac3b7876d0ea61e643d29249170e0f6c2e290a1169a2f9c11d8305031e1ae4339421b839e46040e94215800630042ce81f1193507ae0018c010e560fec0bf8ac301c64a6c3b5876f0eda1d4c3a8873d0e7640240a4814d17ee49bc8fd8b8701560f6c95c8bf5195e0bec8238be7030607ac5fe86b9197907ae2bd859d1a5a1404a3185270946181a0f2c3d3111505fe00181eb180215fc85b81e5180a2ff40bf82150e3e2fba10ac1e5180a2ff40f583dd027505fe0f581e5180a31845f3817f22aa2fba0f5c1f117de05fe0f28c05042a000c60081eb17de1cac0018c0103d62fbc27a857f215e079460281ed0b822ed42ce80e90cf22ff48b1817f19be2f9a0f5cbb5000630042bf90af170e07944a48c0483cb000c600917917de079452e8cd907362f9a0f2c1eb17fa000c600801503ca43c20f5c003180215fc2ce85bf194607aa09dd0a102762ed210bc3fb0b362194420876b244a07cc35989748413000c6008bef0e4a301410482159402347c5da4209800630040fec59d226907e60f281f1041107960018c010f9e2c4c39581ea804b00940f285e30d1e07ac58940258006143c0de871b180224d450081fd162600940328595002a2b0c0f88bef07da0f2439281f9180a15e4086840d248e1adc35a8ea3103a45ca0f8c0030e563002012c00303fa2c4c600857b0a1e06f438d89350b3a14040128bef0e521a3c6028ac300b615e42cd83fb1d2249643b5875d0b4a07ca012c0030a0230042ce81fd162628042bd850f037a1c6c20583ed004a2b0c1e48725180a15e42cd81f083fb000c60081fd04231cac5f741fd84220a740fe4211800630042bd896683fb000c0328a011802438c5f38725180a1ae40b98307176907960018c010af607f40f28b128413007c5f741fd800630043958003180215ec2cc850f158606f438d8bef003e0fb41e4859d0a021c94602857903e3103492c875d186907ae0f580031802035c50041eb800630042bf8725180a2fbc38d90af170e3aac5da41e980a24afa0cccc250e3e30fa06bc57f1d5a035a00ec6af065a08a43328363078600720cbc59d0a2505a62c884fd23d501160018c33003f000c0b4801f032e2ba46248b35000630041c98c1d03d2000c0948199000610143658c0117ba3cfc1c1876b0e361d4c8ad851f1f46422c8fd90090aca40cc31080ab0292149c2a682d9008a0edc13d838a83d3000c60093df00062eac1e586cb080a2f741f680e91e7e0bfc14b82168333000c60082d11889065e0b4801f0006300400192fd27bd05a60018169003e2ba4600841d15d631120b4c003003e04a40b4872d083a3f6c6cc4169800645147bd81490302044c0b48b37017e0994a2f4169a28a05a40ac8f7b010a065c42688568227000c574401f8ca2007c0898199189a07a41a78b3883d30fb42ca8293008d066600f811303d206641a78b3083332ff41f7859b052606620f4c15107de1c7c0db834f16160f045a241b7869e2c4a0a8c59307de15e438f8bf31d0a20f49d09203244a45cc299867a82272bb408981e9151d044e38f8eab1569007e00f811317522f64626871f17fa0e0c598815103330e7c5b4415190b2216c8a283131ef607c40c8817d044618c4a014113803e13d40898baf036e011a089c4f50b861c6c1a78113170e2bfc1c18b78822715f427a85bd0ace170c38d834f019e06dc0f189790862197c0fe820903d62cb4089857902a213f40cc4209962624ec5da41fd819e25e432f84f50afa16f40db83ef0b0e170c38d834f037a143c0fc81eb073e2bda0fcc3c9162615e4206815283e3168442c885b228a0c4c7bd813d02d2084c58341eba5e20e7c3dd8e81168d007e00f81e990b6378c561401f95ca2a3c56183c509ea170c38d8aed154e033c4bc865f156a16540748679168a10a442285570aea1cf456f84e3003e112c56c41e38afa263a0dbc0851ac106be00a80650316167406b8a010a2638d415b418b8006287c06bc0d7031600940d78b24831700540c58064835f005403281af01ae16742898e350b0a16fc38d923b004a2fbc61b816f01c630a489c882f1d0a20f467283792449035e00b8025802a019401280d70317470c8de8fc9076a0f1c85240d7802a0194012857f1f4e062c2ce85131c6a39cc2df83cb0e3648ec0f181b71626035c3df418b8a02062a0f1c025002a01942ce85131c6a39cc0eb81e31bc62e1a0f1c02524760054032859d0a2638d424d857f0b7e1c6c4f240259ce6005403281d1013a1c6c123802500060054032889b1669))))) (q (q (q (ReplayFast.packedGroup 6 0x406a0b3c40b02cd05fe0c080bb1e8628241ba83790d92384c2a78c2d1e21041e05d81070e4a288a083c71b0af20f5c05d886d07f61cac508815114322bac0128167081e446c3dc87bb020e3a1441e875314124e84901917323f640240c4818d12460ebc04d864f00520bac14c416782a22864575802508a60bec3a0891f13e9054650883fb0b3615e405d886d058e28740b3802528021bfc8b986b502a20a8c0bf81c50eba20bc1a59454838b24844fa417fa8021bfc30b857918f2446c34f876682a305444f44167817628441638a1d18c22824083823f05f6059c4d88ccb0ed63a143a0891513d1059e19685af08a50586196840307be0d5c97687430d4e0ab40e28f4e808b40ac075888f1136059c0b0804482e71c9485a416f87da4bcc9434141a31e167c2038cd506b1041e19687b9102a1eea00ec04f175205bc57f8173069e013c8718a4f02fe2e6c10b8b17154e33645d7871f07960fbc2c983a5167e00745d193890ea61eec1d8401d865a28b40278b17154e15e48718a4f02fe2e6c66c8baf0e3e0fbc35687a306ce008c00e81410e0219b41c08453020d050602790e3149e05fc5cd8cd9175e1c7c1e583ef0772212200ec6ad02821acc156913b273a007210bc04f21c6293c0bf8b9b04230e84012417f809e1cac0018d33042200920b9c04f02de2bfc2d0817317361cac64d4173972205bc57f8ba9009e15f4205834f228e2ebc35c845302e505be0bf8b9b02de293c115804f19b22ebc38f850282df05fc5cd821702de2cfc5bc83031b1905be10b817f02de27a40f68b7908a64e0a10bc17f042e0c740b7c17f17360fb40b78aa7175216541494217863205fe0b78aa71752013c12c89e902fe293c7bc882309ca0bec5bc8595261623b43b580670ea6526c0ea417f82fe0fdc5bc417f809e05bc10b8025175206140de8aa70e5616540f6945f058205245d184270d5a06d41b186e9213a12620b7cba9009e05bc5cd872b07ba088c8508a4f172208745d18397219a05fa0b7cba904520054527804f02de2ebc66c822b87362e420b7c3ed24661db439d876b030a16540b78ba309fa14e438f92a309a64db20b7c39b074205bc7bf817e8453013c2bf8ba9228e2ebc11485c3044613dc5278b9f030a112c6a390a31b4d08a638d85028447013c5d490f100290876027872b07ba45e48508baf1afe2e4210bcaa7029608440278aff043a15ec8a38baf07f6166c10b8ba9030a517a10bc57b228e2ebc8a8871b042d0876553814b067606f40bc8d2884232a9c0a5833b037a34a40bc804f1d260e845cd42098236117a0fcc0151d8e01920f8d0b71439037606e8567100907ae2e59212836f0c5c18882fb036e2de47998be10b2e27d40f585a124ba000c1ff93012556036c55a80a7016215e493787f119761d74264879f09f615f42b541eb9e662f844fa8b0b1bce4f4c3b5875324de2ad485480ab192e2d520dbc1b70dee03da0dbc57d228e2f8207cc28128a500f60c281871635000e13a83ff0e1245240328015036e39cc01e92a92556169c0f58295043a08c400180f9056907ae0db914900ca1c240f581f905660a9c33c8ac104ca43340f841f983d60ffc8a48065002a06dc01e92a92556161c0c0870903f21c6c108820904f508460fc871b03d639cc0db914900ca1c2433c91bb045a0e5c5608247219a08420f5c70907fe45240328015036e00f495492ab0b4e009a01ec985204a036c7de8e73036e452403280150e120bec0f58223052a08c4001803d056907ae0f58e731f7a06dc384827904f608b48dd871b0139088e8a48fbd00ca1c240c380f705763522108d1bb0445082635c83972186096c42190cd0e763ad412841f98e1202720f5cfbd036e452403280150e12087415981b72292019400a8709054e07e40f58679219a2b0413241f9843a0acc0f8c397046906de0db8fbd22921c241ee8e7321421c6c01380ad009e46ec05d41b7834606a468841418dca3db43238f62821f08a4477410d9e7e02b2082c48b0072111a01dc3770d0a207c35f8001104e1e244714025821e041458980251d262fbc01d834f140100ee01d810d17cd00ee5da810f004a041458985a121822fbc1e590b50e3633640fc8c04804b06dc5fe8bf7028230142c984fd004a29740828b13021e07c43848bef0e3e10b45f3840300763e141f180db170e3ac45da41f197ee009452e8ac302f252420a0c1051626043c3928407004a29742d08fbd19aa3ddc09e814129222b0a0a0c5a10afe24ac0a084a7102d06de08785e9020a2c4c08791cb17ce0844086c02507362972012c1051626043c0868a010276016c0db871b03e22fbc0128bfd113630145da81f992fa2202012c10f020a2c4c0db871b004a2fdc2ba90e317ce14c427e8725180a164c35c90c31b8a21044218ed30f1a1cec46f8dc083e307c40dbc10f020a06c4589413b8e12035a012c1051626043c0129060821b043c0db810582fe2b0c09d8bef07da0f24086871b04122ff41158bf7058229740fc8a01020a2ed2160c595030a31ca115c10f021a04ec3928c0502fe08245fe85950e362fbc1f68ac3126a143c0128a5d030a48cc9b6876b0ee23a2c42381531d4644ec32786850be21a8a086c10f021a17a45fe410d8582280409d8bef26060b5c60282c1140204ec5f7817f15861dac74585790e3e) (ReplayFast.packedGroup 6 0x2d6a0a0ca9316a22d4c57880b792a60b0204ccd2918d606fc6a3405b81320d3c04c815109ee170c38d910500b602dc18a82fb02ce2ad45858bc917a60f2444285770281059e05b809903a606040a884f70b86206438d831502ce05a65928c3707ee166407481f70cf22b2a0b3c09902a213dc2e188190e360bec9458f2112fa2ce20b2d1dd28a612520a8c0b700b602641a781508283103c3dc87bb1d0a1d4c0a0415189ea033c47080bb025e3fdc890414187da509c0ed80ab029207bc09740ef97922c946178c3710f6303202dc0ef02d604a427a80ef02d604a42bd9147016e074c0b283151f523dbc2e1801f0e3605047eb88e10cbe2c9461b8ad11792016c33c85790851053e14d81f682833f9c067812e81df075405bc0b70132047c092812b00e204e405481410486073c0778978828304940958099010e01f40a091210175050604c812512f104e62b1863e826f38cc7d340ef859a0b0c08f812500fa0c5409b856301521a4c21580ee826f0b341618099023e049409583151ede16f42b380a90d2603be0c98143194102ee2be93a9226902de04c812b1031026618983150252026438d841d225e374400b8399252502660948313062a0bec04c878f042a005c04dc39901e1026605f8017251602b2025c14f004900a605d804b142200a438f8651144500a60258a110052273c04d8025013228748e5817e8133012c508809b004a02644e0801501dd026605d80990f763a2c04d8025227228642bd87530f7220f401489cf0b4229bc61a89b1143a438c50481732186288a04dc0990f763a2c3a987b9107a026c4f480b7138215e48fd90091d46054c05980af055617c446886610f7220f43dd804b14220f2c01489cf017627d418e83eb168a1d5c51181390d0e33643928a8d141208f46fc40b7817600a44e7814119da288a04dc3df01321eec74587530096284404d89c120123a8ca4781490d32282421788f6813700a44e780bb162e463c504839b136102660258a11079602ec01489cf0b4202645118cd9080e28241f483930732103c01289db05f605044e084532602297a04cc04b142202ec11f82fb013228241cd8393136200948c789c113ea2a6422940998096284411f8029139e02ec87189b107420e9401289db02c2114a025c029139e32a405d4029817600a439585e9017615f450e8595017602644d880290e5604dc4e0882305f63de48a385bf144615941fd809b00960604a2f814903aa149c02990590b8a06dc05b89e8809700a405d872b013226c409b89c1039e0524804875d1d0a012a04dc0bb00521cac04c89b1228e288c09b89c110463de404d833b14324ef43ae8e8527423cfc0c081b709e2086a09bc57f002a07c2014c151138204dc5118a110e3e00a20a8ca11013226c404d833b035d04de50880bb026e026a04cc09b01320e84508413799b205fa04cc09b0176026451183970319026604c8a1d01360fec09b89c10af2517209bc09b01760e5c504810787ba225204cc09b0132041c50880bb0b3a026c19d83fd026e288c2cd83fb02a21c6c36882070dce1b8c4e085fb0296517c0c08fb70399054605d810714221cac05d859d01361b4410386e313821a649d841378e523d0a083c3a10137009405d809b142204dc8c789c1020e00a438f8a2319b2012c3b6873b02a2287480d81670dc61ba43638169185a26620b4c0bb004a04dc04d918f1382041c50883cb0af200a438f8a2319b22824025876b0eda1cec3a98151143a406c0b386e30d66076c0a48771037a0fb443689f5085e27a414b89ad1e5e1d5c073820282cf02ec3568a19185a05a450a4151817604dc8c789c10af2026c50883cb00521c7c511804b0ed61d4c0ed8149020e3a0c8cc9223239a27d433683bb076a1aac616862106ba192c11088c513d104de04d8a11017604dc66c8a230e3e24ec4fa4137941226c404d839b1421026e0a880bb0e560f6485091871412288c4fa809b10f6287204dc0bb0e56026c8b283bd0776208c1ec81ed216e158c09b81d50c120d74141803720aa51b46ba41378176026c0cf918f138215e41eb89f5030207b40a48ecd026e077c0d3875c826f02ec39590b70ac645941de80ab28d9026e4d8818101761cac0f682f5026e026c5118a1d036a4e841fe88dd114a109c3b5914d0d3228643ed82f91381054617a8a2307f6166c05d872b02a226c40b393a101361db450e873b031227048a690c507fa05c423c8a088313517c0a4814d14321ab41b1852b0dc61ba424c860b0916188c1d441678306061450487e51439054617a8a2307f6166c05d872b07b242848c789c1039e0524a2f85e9203504de35982f514460fec2cd818127421dc442388210e05026e17a8a2327421dac3a983fb0b3602ec395859d040e2704a2f924b02922864356946280973cfc4fa40298af20f5c43683ed02a2059c207867722361ee43dd85f11d0a20f43a991fb201200a40c48a230b361bfc8b993a12406185c342864f009604dc04d85c883130fb41eb815102ce103c3dc8e85020e02ec0c48a1d24f2063666c8a08831315e40fd867682a3102c08380bb15d628640a88a230b3e456c0bfc3931411059e2bc83d7004a059c3a98e8b23f6402475186f301560ac40a486990cbe27a41b289f50606276a0b3c3ed020e02ec3b5859903e6059c511817f19b2)) (q (ReplayFast.packedGroup 6 0x26c052c1090042085400b83930049026e0148073002e02bc08980b3016e026c05f80a5004a07c4075c021042a02b41e5900923f60524055820d009e0a5c08680e906d5026e010809b042902de052802500e6005c0348021042a101c2d38fbd20564ac407584ab07324b7c07840b380e602940128017015a0adc17f8085009e3bbc11090d7034e190c33340af814a49cc01240a5804208540398393002d01ce8a78069815a009c052824900d202cc01082150052027438d90c31082074403982fb015d01ce0108215250a4e3c1ed8072816700a404e871b0042085463080be815f01a4014809d0e3602941248015022615e41eb8021042a009c86188411d161bc434c81d1108a1e642088413015e013c77a8add01e102be3a983f5052e02c4545875703be498c0124069804e02941248021042a0504034871b01fe02b40948d33015d01a60568141014a09240138021042a01a40278cf307fe02be43d80be80d3008410a8027014a092486188450f32210474587530282164c1fa829707aa4524089857902a63a8c3ab8a8b0cc6198434c832306520c9c01283d906c205240b581df00d202bc15880b309fa08f495182ef09ae0bc2052c0ad014a036c8e180e9017d029605282fb01fe0aec05b40ff8e36058205bc0ff017e496c05b40ffa1be009a052c0270576029492d80bf01fe00a404e871b21bd03fe013859b004208541fa80ff0e363fac04b80f100b608ec0279309052e0f543cd879921261dc44228ce506fa1c0a07fc027004208548b98845108e1e643b882f306ea3392052c2bb004e005c0e8872d083a00a407b85971d6238ac02d804e80e70094545804e804301cc01280a5004202fc07f8017021e00a4096818b0226286c981412d81fe005c039816d0049043e039802501fe005c0b68021017e16640cf810f022601cc0948021017e03fc00b83ed014a00943658a3f1dfe01a489c882f1d0a07cc0fa818101b60e7c1c780f1048a0214404812c833f043c08980ff002e008405f80a500e600940138eff00d244e462b80ac821f008405f80ff002e0fb40528073004a075c1d08aeb021e08bc034944510fa1b446988f110b320db207fc021017e0294056819f01fe01cc094914e833f24ec01340ff804202fc014809d0e4e009c052819e8043008437e801700e6009407f816d874208ba07fd2fd004302b40108113004e0294039802528022d12010c021000603fa010c14100e604a40138403014a00940108a87015a0aec0898597009e0fe41e08700814b01cc38d809d005204a40528df502c10296039871b013a00a409480a502c3025c20e40a580e61c6c04e80290252025c38d8f43017e01cc04e8029002e1b2c28f8fa30cda043c85780a4821f005c1f68249004a044c00f857928ba08ba039c109065a00a40e3801700e61c6c20e8df50a3e10143f680bf0cda18b475380a5809e23140564073821200a40e380a502260a2c1178073017e05b430840a5821200a40e38017065a029405f83ed00e6080c0b08217004e166c9d09203244a1c040c086b320f202b41da82e721e61eec11f40a5865a462c12480ad021200a40e38017065a0fac0b0810f0d661b2c0528026821f042401481c7002e0fac201857920923c940d4810f056e4bfc82f86770c5a1a6416a946e821f100c7928239209206a40d181090052071c00b83eb0382013c5f982ff052e1e54178866d05aa043a0e0c05b0426297a0b0c841107a07ea087c1090052071c0138017127a05840274073821200a40e3801707960cb41f680730226080c10d8027274207048048a67015901ce0848029038e005c0878249287a3a141d287b901e201cc027865d0159043e087819f004d043e1f0832d080a380c36a87af201a0e34316865b00be093421b810f06bd086e0848029038e005c1f6885503020cb4101859903e5085e0848029038e005c196822f25fa265414580bf0492044c1f68855030249dc101c76b1d0a07ee8798bf307be013a0e3c2a5004e071c05683d9065a07ec05f80030d02044a0fdc91903ef452408941f18eba07be742810c833f24ec056417fa7ba05fc0cf8c8e834b2bdc5b781a516c907160e28087041204ca0f6cd8f204235b20a5c415070e2aea025c0250296012a01dc61d0075078e80185be83b7352c0e18c76839b35540e18c8e838b021c27b8134837f295c49d8a36836f2f3c0748b2a834f0f7c19886a706bd067e2358c94831b35a41378c9318fd05fe23b874882830aec05bc0f70e5a10746e9405b816e016c1898315002e03c41d2822e816f05040bf80b7031a0c541d28166831b02dc0bf866d0626167c3928c2711261d2c38885c30256376c9bb40b782fe0c4c05b866d0fa2062205bc17f062602dc2bd9147031102de189817f031205fc3368141220a0c4c18a859f184e3a0c05b4189a8fe2d1a0bfd01d02e105ce27a81e282e303dc6e041678a4230da0b2c56120c5054689089788283033c0a082cb12f1050627a80cf01760d3c0a0805b09ea15f40679105062605447e38fa70b8616f44708a4114f21b7c36e8565059a059413f8167071e25cc22390290a51059e0da888704ae37f470485351a990596245812f02ca317a0a8c31300b6290427a857d1f4e054408f883304da36f20a8c05b06261b5a0a0c0cf0cd225e205bc14107362a545798b59016e) (q (ReplayFast.packedGroup 6 0x192424a81eb1fe50a1600284f50b861c6c89a8587203a02e4055827f03560f2c0569145055224040a48a8f16724c4c0ec427f815a02e459241d1981230c45908b9706122f120a7c0b9035600142be84f500b604e40a780871f4e0744302864901d63bcc9b0414f800a13d480e857d1f4e02b405c800d003e09fc0e98181029e20a4077414f8172001480e816709ea170c38d91350b0e02b402d82fb025e036c142814f0ee2211c8b98c36850b2c0c57d85b3164d09fe05c8085035509f698d87be84f7414c84e80ed213500767d3801c84f301ac6354169823605a212ec25d04e633fa114cdc70b7208a46de41fd8ba23fbc67541ef83de07f46d081e71b5107f60fe81f31b35048624f812083df36946ce81ef1b6506fe13a827914d606fc014919514ad0346751815324de03420dfc0ad04f206fc13a4279800a1cac13a8005019a28bc0d88a3721e200a413c82c527a509e62be80b7216e019413c83db01ee03d42f090a1036a339c259832b055109e654081bf9cee06fa13bc4a30a3909d605b8a8084df32240f88e1484cb387c70a81ef1c31096e32b8e4884a3345c126ccd70a6a34320d2c1a5004909265b78b5718c22bda112cd0b015e07c4689877f1a1906460199318802b0054032418f821a369209dc0050b4204ec07d82fb0492114c109824d00ca063c203902b1f7a064494c93011b163ae411284b102f9089607d824908a6001417d813b04260934032818f096200142d0824901f60bec09d845304260934032818f080e4c048718a8d044a0a3416c90330fa108961248213000a0bec07d845302760934032818f03aa362c2d0840726023ae411287790e4a17d2126d1c325323f248de83bd2386066c2d090452682074c0118f7d0116029c75c8217053a06b20c7c24901f6114c00290e302760bec0d8871b049a0944183818f14ee1d044204251849209340d8871b000a438c09d8ad1181a30dc861884101f6114c17d8740849b0014871824d060e15bc012424d800a06c438d90e3049204ec5688c0d004a30dca0090c2836306c4002421381f60eb41094249a2fa0012123c247061e0c2c5cd42478e422d7a122c21b0086256206bc0d70009090e0868c8e847b30a41878b64832f065c002423b8a26001211cc59d1e3508d67f090cf0265009e0138128846325cc6288b3c845f415c2f692091dcd08b61eb83d5154d08ae2788f448437086c6de42299b3e07f46d8422381c600a210ec10d1b4d086e6d381ef1b3d085e2b08e33216610ca09bc59d02ca377409b415182a202ea10ac0c11649084e5af816382c600a2106c46304f902be23a80ae80db01b4057420388e602ba0fec471015d07ee23780ae83ef11b405741f388d602ba0f8c469015d07be23380ae83cf119405741e3889a02ba01dc257007502ee27a80ba803f102c00f41af881606ba084c625021104ee07d813a81af03ec06b41df978214ea082c5fd020907460038424839715fc40b80351d49071e8048ae4838b25cc7cb41c1836e306c1cd8c2e836f001439285e883570c6402d831e83531b0c71241a78b8600120d1c4f1000906662be82d928ce13020c7c4e115a1062e07180e515dd048e2ce81e280d701ac05740cd800615fc85480cd031606647bc84e509e202bc0d18a370b36038c73a871b216e019435c844b031e18e409192b4834742a40668028833f13a40574199a2f22a020c5c10714c5061e94080ae80c700140318f1108f618cc77c817f8afa3e9a0b6c57d000905ae002863300c6167477c4169801e020a0b1c30f060a2f220b0c05326be20940d9414b88b6428c0e987c8828332240e18d50825b117c09a41139792044c0b441298356125c0574113964a0614617410fa102128c78d410d889602ba084c481240903fe180938c81e306f40a5406f80de02ba076c555259903ae24a817f015d03163e380af818a02ba073c5e9000903160028f790afa13d432885c71b5e03dc07a81b719cd02fe3958004815f02bc61240b984b20012057c0af016f194400240b389620012057cc3f015e46545e740af80521bdc20581990dee1144056c34f000902960fe8004813b0a14a35409b9f4e0012039c165000901a62de8004809f1674002404590320012013c08d012a015c24740218afe205c0f38ce300a23e1a00bc4f70389001600b8021042a00141cb822e802f009400b80270e3604240148feb000a08bc0108215073a03c2013c109005201141ec8005045e008410a839d01e20c5c873802714720eec1ff80bf27421dac87981f6808b00141178021042a06040c18187017e03b41244017802e008410a8005073608ba002c0ad013a026c014807300b604a40348319008a02fc0029273022501160229144800b029404d802900e6027402d8319010a013c14b8021042a005c1f483d502520cec17d8069037a0a440f7875d17e61c6c0578285239a09240c792790ed60dac3ab80e7064e0dbc7978004815f07bc3ae900902924cf414786430af20f540f7875d105e40240a489a106c61a6435386f502ea197c83d866d09a902960108069151a02fc086809d004201a4546809b005201cc094805b0632021413b80a5022602fc00b82fb0ed61d4c07540a582c60f848b5835d1342072c05c80c50776017c5b9409d80e6026c014812905ea01a204dc069013a1c9c052407380e6) (ReplayFast.packedGroup 6 0x86ca42801f04ca09ac03e922d088e3a7408a80ec817b07f407c80bd005e0a5c135816682a3367c6d381e71b6102f60fe804f01de04940d380710ace021400f86df019e02f411783be81f303bc09281a703fa013c132826b0ace00bc07c8297010a021c14a871b0dbe02141048071010e116c06780bd045e20cc0a883bf003d0546017822d15a22c945cd8c37185e15e4214810d055e386a07cc12500e2021c0fe804f08b60aac07c40ef82a20494038808703fa013c22d826b0abe159415580ef01f20a14889801f02cd03e67278e4703e638fa077c151005e049409881a703fa013c132826b0abe159414b86dd0dbe03e48898fed003e07241c780ee82a3021c03e8150800b057c00240498092001208fc11f00090b8681c800485b74a24002401d803a001200bc017000908a61148004842f085c00242d9a56e0012117c22f00090b5e2198004845708ac00242398472001216acdcd0009072e0e5800482c3058400241998332001209bc13700090b467738004859b17b4002415182a20012091c12300090086010800481bb037400240bb817600120bfc17f000904e609c8004858f3acc002417382e60012162c5c700090b0ea4f8004858330b400242bba2160012006c00d00090ade4708004856b495400242b3a3c20012158d00b00090aae8b6800483c3078400242a9913a0012153d46700090a9685f80048547497400242a1a1c6001214cd01300090a5e4118004852b20ac00242939f520012148cf9100090a3e7b7800485173e5400242859ef2001213fceed000909be2bd800484d7167c00242658b42001212dc725000909662df800484af16ec002423f8b720012107c5b70009081e2bf800483fb44d400241f99c2a02bc64441f18d7a00120f4d1470009077e36c88aa83b31f147e941d783d23daa0e8c0571d8907364ec83a113ad031624980c4838b070463541c395ce0012016c02d0386358a016c2710059070e12b826b18f904561b189a711e504460178d8c807f50840178039007d041e0048007006622b2070c19b21e9033601e8c5c800700148bc80030222001485481c3019a02ac17d810701f6000c3958ec71ef2081c03284e50b0e06140708de70229044607b82a91b81038607081112615070e00280fb03f1041e00280fb020e07e406641079d8e041c0de8003036a07060e18d46835f399c8fd416588a609920afd18f035d00fe01f813480b7364c02d412f900e07f2021c4a300861474a1040a3842600a2024c6210c963b444158049014504ae66c8004824b13d4002411f82fe3f8208ec02f0269029e6358d9f03e2369a04fc0a7013e130a089cf6b1dbe130a078ce2f192207c471c40b384de3862051c7050541005e939801704b20844617401794f200bc00b800c805f00bc05980f0805f00bc08e80a3005e02e4002811319b20702089c02f014a310405280ad005e2ccc08980a301720bec1e58ad7081e1eec3a9910715c9047605c80a5185d03c6052802f01e1044e002802f014a15fc8a380f181ee373c6e040c1a2a2001202fc0611f06020a02dcd551aae07dc62e402f8146047c07886ad02be03040c28531037a02b401782bd1a8d00be08f800501e21ab4017843b0afa14c402d805f12f207ac22c84f502ca490c3e180a3037a04bc075820f0239017e051811f000a03c4356815f09ea03040c28531037a02b409280c90256044c07581b500be376481c94a88257028c0de80ad1ffe351a017c00509ea00ba08fc00501e249cc27a80a30a6207140e6811f0256189409441cd838a001409280ba838b047c051853101e249cc2a880c1030a06f40418f611a8d04ae0de812a82bb1f2403080988257020c3e48ef8823f0014078927309ea14c405181bd015a04ac4b98f4b0106047c0a7c6131b4d04ae00284f5014603040c2812b01d6047c6a18d45099e334a095c00509ea047681c88aa8227001427a80a3023a0494075903904b6094426781cc81e3028c06081850b2a14c4108811301e2028c05c829b029e028c05c812b105a2b4a078c0a3037a02b405c800519b202cc0da817901e23472089c0a3000a02e41088531015a15fc27a90f122161c6c089414f87f62b4441680248257028c05c805b000a2aec5bf8bf107a633640598be317d63d047e091068183030413f82110145030606080ad24e62a3a060c0a3015a04ac13f80c10292053459686ad029e028c1b1828301050306051839b014602e41eb80ad000a0bec80487610ea61f743dd815d05f22cb405989010182103a0aec23f02ba2c6c3758cd92885057676780c119b24a4a0a7c0a3015a016c0a4814d249a2cb2095c0ad02562cb416880248257075c05c81ab016603dc002853100b604ac27b864901123b6424a8f8b02b904ae0598531029e028c05681c5023e04ac7f08fe8838b06f469d8c99038a070c6ad414f815a0aa2074ce7704e9028e0df814f24e6001427a901d0b860a3c148828b023a02ac142871b226a161c2be8fa70172074c0c0882903be3eac05c81df03a6060476580b903aa0524056805b0eba028c0748ce08147028c1e581d91569028e9d580a303a10a2e00284f5051e0a442be8fa7015a02e402d828a8523001427a81390afa0494043807d097a4484470428f80b61fa2142c0050afa13d47d380ad0172016c142828b91c204bc0d58ff702a2)))) (q (q (ReplayFast.packedGroup 6 0x1c6c09c8ccf070208bc19092d7048e197c6b58d8f078603245af818b02dd04662458489034e047c6de81cf02da0a3c03c808b0e36011401c81371ad6417413d8157023104de045806504da0922096d05d1ad6048e1a48024823f05b421d823b051e161c0898969028607240458181017e019412d871b091600a4109811f1b8a1b64787812306c608140d2412384b6417413d83df1c51047e08f8421186d047e24d8a610d722b3458d83c904f9044e0b6828f0116014c05f8039032600a4089811981ea24da089c321048e3632082c00f02da026c032811f031e003c07740ff807a306c0c18b3081f303a456b40f3805e0a2404a4017802e0192074c0e9030a0852078d29905450246280826f009e17ac2a58090807f013c12b400f801e02947f08da7007e0494073cdbd03e636c2070c4d109b100fe01f805b824a05b415d80f6807f003c092816d057602b4052803f134e1ffc0d386dd01c100fe078800f020a07f42b28fed024a1b7c0d3400f824a00bc09980f1024a04740b680e701d600fc03981a7005e1b7c0968fed037e003c02d40f1824a03c402a816d01cd03c609281511fba04940f781a701ce1c6c11440ed824a069a073c125005e01a4027823481c337044558dce81bf02cc83f89de81a7387c64481fb1c3103064b98f4c815f07e470f408598d636f40578d9e80ff31ac0fd8da680ab03c402a8c8d03ce323a03bc0770c8606aa03bc0850c8602fc311812300ee00bc0d88ebf00fe0ae403280c100a6405404840c183b20932042c0a70c8602fc0428929010f40440ea4085805e00e498c9011125101fe017831a80ef188c6e2405581e207dc1018e2c801300ec224804f02da08ec00285010bd60b6406082b0800b039c05f80090076112407380050411002602a800901cd01560ca80530392034c80c40099c6a00ec22480050436093c02781fd0a621b7436f8dc500aa01dc0048289050e0a5203bc19b039200ec224821b0dbe144436e8195009e07f40d08e89006e33841b1824b033d015602781fd00761124002821b0dba152403984e503921b7c288871b1c6a093c0cd8195030240dc0db805503423a2403f8ce1009208f459d89f080ab2cb403380090c8e0a1c321836302ea0a7c00d866d1e2a4db497389c3183202ac0ee401b999e41ec10c865f010e283a002c20102da013c04d84a321b212bc01c9121020a07f403380850182073c00d8023208a01dc02a91c301c24d1473980d70642037c00289d881c3420482681ab03323d4454d80290aa62cfc07f8b46803700e48408e9d02da026c25784a30402021406081cf02da013c0fe801b055606b200dc04f03fa006c97180f51e7103060278d750a8603b2042c0390109027e0278071817e096201dc04f02da096405f803b01820414038809e81830a4c060850109460b0a04fc03b0056022c71a807700fe013c0fe8447210205b42e5809b0946436449b831d174d02160828e9d0dc901c602781fd01ea00ac03b803b011601fc02781fd033646f456a91c3026e0ed42808f7d021e3a749108085268100ee015808b00ee013c0fe803b00e2496c0cd91bd238606a410b83b51efa03cc910809f01f21b34859866701c2059207cc0712386013c0fe802b00fe01dc079808b0336085c0bf809f0cbe3d248de83b51efa488492d81b7058e38d4483829d268200ec27286e505061a64146802905f6036c0338dc1022e059c3a78e8b1ea501c601581b7007605fc0458e3500ee01fc02781fd040205b40ac8071043642cc22e86e502be044c0dc8ce080e301c416b802b00ee022c0bf803b040206dc027816d058e05642728e3500fe07f403381eb21663c4422e86e50bae172c0af86b10226419c011893701da150497381cf01560524141828d05f604643a787510ea61ef407c8ad103ca2e6a0f5c02b011600ec10d415f809e05b425290d9004603b4283854103d6073c94e8e0702bd0b5e100804f03fa0aae06b80288507013c37291a706b606b2100c0bf01cd07662a9802882b3013c2808efd02b20802070c04f02da0964141934101c2066c04286d90a9d00ee01586470c860a2414b8281050e05fc03b807f009e14c4073823f0dba1b7c0ec8dc521b2008c16d850702ea0a541558381198a35e46b3803b1b590aae02781fd08a6141c33342959ac635dc01d8d9480fb04e4166402b805601f40bf402b8056013c029805700f20b5c2b082590413082410d407d852a00d40e780811c6a00dc0de8da71dca151c7ee8d6b1a5236f41a3826d0f4e1dec3d58d7d00fa371214ac04f03fa02442418da68057013c0fe802b0526152c82c402b80560a9c0bf402b809e07f41168d67020a013c0fe822d007206f471e82951a72072416b8d5500e6122482c84af1d3a01546638e41005637f214ac04f03fa08b40828e3d04da00e40a487a726321ddc31e422d8072015c23f809084131b742a7400980120044048419f965a038c4fe415f88120b7a07cc3cb154903be0cf802881db05b476040c9951e4b2457f40bd87925032043cad125922e6a015c02b06ea2552042c1c9009e07f401a81ff00363f240be407d86ee0e9a038c04f03fa00a200fc02f06410036043800d03fa09ac01780f9003e0a5c0b3401f810a03bc03881fd009e159400f807d01924b44414915e80fb021c077808500e207f4027845b017a) (q (ReplayFast.packedGroup 6 0x6c027804900fa007c12380b3008634da03ec00504a600ec00d8ddb03e21424158804f009200ac007807d15123f94064821301bd01f66ed82b1095e0a9c933401b801e012401d800504a603ac06284ad095e006c037806d04860194027810f24cd006e0078253003e006a037c00f0051018e15881f128561ce2024c2d502da027c01581bf00de018c01d800504a6376c02480bf056637146478c99193a1be40868c4c80c700ec015800501d604940d18201037e01940378242807702bc049811104a600ac03e8063012606fc00280a30076123c21d80170122016405c903d115502e6017825e812301f4129802b00c60014051803b091e10ec0df8093002e01d4017843d128a02ec0da80b901863d44160905701ee333c04882ad0c69030e12987591fd20e941608166802f005c5728c4116622f640a68f3f0ed61d4c0e340bb81760b0407b80e11fd102ee1298251207a0972049c02b04a6018c00280a31ffa076416080f71bde343a045c02f02420b4201dc2530056024c051803b04a600ac04980a300fa00140b6865500d2069c48786dd241220cc04593af00ca0af4455407d809e094c015807c815f00ac12980a302da0a3a051c12503460252049c48b00c501f611d8063801e0252015c035010e00ac0b18d8c807704e4168402b810e046200dc0a301a50016002801b04a600ac01d8063012601f43198c8080fb01f401a8087000a018c21e8253012600ac01d801b034600dc057817f1de501f60028063087a10ec1298093005600ec00d81a300fa00dc05d823b023a05ac05740bb9dba08ec0278ef902ba06fa03ec253000a00ac01d8063012618cc00d8c8080c7001401581a3027209fa01dc47d0f6a09fa015c0050076006c015806300f902be129801f13a631d203ec253003e08ec0b58f5080c70b54002403b800a068c14280050056006c129801f007605ac11d403b9fba00b2015c00500fa00ac312866700c500ae03e80cf003600140d1844904a600ec02b8af500563bcc7a882cf121e08ea01dc07d0076001203ec2530126006c002847d02da035406184a900fa3bcc640407d809e1154587403782da05d433388e48037094c00280370035018e0d1807c806f068c0b6862508fa17fc0ba849d0b6a4824168401b800a068c129801b005e00dc06780c708fe02ea01bc139045d006e057800503461124129806300ae11fc01b934f00563be42e58233019a058c00d4063800a068c129812900c610f421f8c8320aa45a415b40af815e0012066c2cb05920a42057c0870346094c0f0823b027205ac0df822f015e04a4641808320ba0d4451a40af834608bc02b847f02e64d3a038c16d00e102460ba8ccf046500160078253000a039c06693d9010900160738f11000a3f846404005801e039c0668253000a024406481288123094c0078005009e039c066816d00e202ba002c09501220012057c00f02c602ba073c0cd1e22094ca2c8fdd0c4a192c2ff80ef01ce00b2077c0cd04a641d403e40cd84a63f1c007810501de128c07e8253054e417411c82530126433c85180650232021c151812f037e01bc066411984a606aa077c0fd04a603bc082860b20aa0ada082c25301263c4464040ef84a6024c788920f01de063207ec25301263c44641409380ae08b423f8039006a024a02ac49100a900ee0d18128803704a4247844900763bcc131400983920022006c1d3001303f4004800d00ca068c00d8db0817b0f2405e8aa5167103f607e844900763f8207ec00d0012019404e80fd001a002403288ab039e02740828009047e083c10d84a30ad609dc34840fd8dba22aa04ec0ed02da0ad404e40f182da01a2043c16d058a021c006809d81ea07646704087817e0b5404e8201010d027608c809d017e1b8c0ea82d52022029a04ec29704020a14092801501fa02741fe82a103aa074c09e819d017e1b6c16a82a527364efc0ec822518b1027607e8201050a049400a80bf0db60a940ea81d3027a0b5404e934502fa03c40dd40fd850a049425780bf0db606c425680f51b7e00a40ec80fd0dd633a208cc11909020a1208cc6250402314c0e9409d817e0274494407f80fe36f201ac02f0ca6003a010c021006a05146ef8298802709946ef808f03fe004c0b04113a0fe41dc14c410984860192080c213015e41d405940c98192039e12980e7014e3c440848c5e8193094c06440e7801251e2064c21b010a1124015947881433d946fd408b84ce0442043c6e70dd2437404380c48103003c0ea8039263101e60738da6803714c4272801b0232069c298807902da0a3c0458285008a04e4039827f059a123c9ac881b24123fe417086df049e0b94455946903920d8c2888c2902022ec203cc16d051e08ec03c808b0272121423f816b1df2074413f82cd0b9617540eb92090cd60814167802385ca2d1a00dc4e502da0a3c11d808100f214c409c801b090a11fc0b58ef90c5e09fc16685cb0baa0e3c0eb866b032624da00dc4e502da0a3c04080790a62005404581a70e360a14022813900e603240e4819302263bf4011827f059a123c05080c3103648248f686df19b609842888b2d003630a4111816e819301e4045853109ca069c14288ab05c218bc36c843d1b8604b445586cf0d8a05d40d386d9039e14c400a8045065a3b3407b802902da22ac170828f034e) (ReplayFast.packedGroup 6 0xfb494d89911d0a2ebc3dc801f05f602f2010c0010041008e68c80168043433c85181fe803b00840428113014d00660cd800c8017041c0054015810e035a001c0710003003c0278065001e00a40078015041e013c0008033010e099400c806b006a31ac04b80c1005a03cc7cc80030a461ba200cc1a30029000e0008015041e025c0018033010e3e640bc915304ca0004043804f036a00cc01e8d46802b0a14000c00f005209940008b2504d62ce4002d19516150006007800504d60a6c0278001002a019413281d9250e3a143b887b9108e00643fe90df02ce02f417d801f08a50066007804f00ca09ac14d826503b24a1c3b6873b0ede1cf400b801d000b003c13582650372013c000801501ee03d400289d519cd0016002800f04d609940dc80f701ea0062002c00f00460994000826b0536161c0dc81f50ed63a2c3a980f50aca0f240aa857923f640240558149000a0cec1c98047016a308419c804105ed001601283df23ca00145b78645044210bc15f93f305b9008e007826504d606e407a810a803f1dac97881770049007600780010e36069c272804f00ca161c0f0810d030e137437c855b0a7e0604006401982ce339a000c00f003a000400c816b009e159c2af8565003e3f84a4084830bd6401c2929035004e175411580dd05a63e3c296828c803f00640df804f04ca017c0e2401d803206fc02786251fba3be403081c480030064000801f003a00040118019037e013c041814b0f923be477d8e4c804700640df804f04ca412c0ad8fff038a007e027801e8003007400c81bf009e0994000904b02b63ffc0e2805706990006007801d003205ac0df804f04ca00044b981b500c23ffc23090a31e963c9477c8083076a1754a408483005e4d4c75e9323046212fa000c1c5001e0cec0b5804f04ca3f847ee9481090618bc8038dc50c1a36f47cc835b161208147ad88330bde18ec407880d0eee1a0c10f80010062028200ec1bf006e05e47cc801d0032013c0308022806f06fc01b8083001e00dc2af8e65003a00640b58fdd00ae002c046831d1fa100de00e8019009e310c011cef90bae172c358401d8032013c011801d18863be477d8e4d08b5007600c81bf009e157c732801d0132007e7f08fdd2902120c31786e4803b003c00c81bf009e09942b281b50f3a11848518147117a068c002802f003e0072011c019037e013c13281791f32118485188bd005e020a00ec1030399006600e804f0032083c01b4019801e007402780650032077c0d34019801e00ec00e81bf009e0194132803f034e22ac6e186dd1f3203ac2478945087a00640bc817b1ce63d6c11b812310650066007803f034e013c032801d11561b74075803b0e3606fc7cc848f128a10f4022807b04ca0d3458480191eb604fc12080d9056e3da40114045801e03ac027806504ca09ac61d808d0b9e1f247398233022a08145a792ad16ad00fe007801d009e01940d388ab0dba01e201dc00f003a013c032803b0aca22ac0d386d90dba484403c403b841e013c00e80379b8e099413580f91a8d007600e80370346003c02782650f3a053a01bc00f009e09944b980c1014e508403f401d801e013c1328037018200740df403784ca013c2b281c3134e4e1201ac04f0a8a5164373402f801e4ebc15e40239bde329200ec2790051005e014800f803a003c01d80ed0046022436e8035037e0494039807520be122c05280ad005e005c4d38059036a06cc77e8131066648241c583b526a639fc0258d28802f00d4007803b01da008c0df84850dba016c05280ad024a37044558dcf002e09ac1454023801e00ec044803f004611fc01b8049024a01142668da904e60622024c037005e13346c44023806e049401d80ad0046046c0454023807e37b4007803b011200bc00e8125026248240f6805b014a3bcc011403f80b6370201dc03b003a0494017813318d200fc02e8c67099a31bc81980ea807f02b4092802f02663adc09a403b8076019c01f403b806a07040df401d807601240e0801d18d5012600e803f807e00ea00ec037001e00bc092804902620224088813901f608340b68197059a033c11787d7091600744198813055e372413494811b550126092811b056d00fe092802f026605a409a403b806a06fa01bc1251b6100ce04381be8017002c01981ca805b00b410d80f3052d00b60df800f0182025410d8281050e0194129802d02560e3c01b86dd0db603a471b8df11c86382c72c80311bad00de1b4838f1aaa354c6a58d4d0db600c47df8e9b1ab900b60078065012a086c140828701e606d407f8d551aa635446a58d4d03ce078c01885f71aae00b43c18777102242646ac84b5195500b6007809504a601345f6401b895e488480c83e104ee032a002c0050092006c01d81a301d601540168e2700c63614129801f048e415ca11402d803600ec00281a301d6094c0168037034605b4313803e806f00b401d80050036068c02a825301d617f40148641006e415c01581bf015a00bc037943b00da0502037cd3704e2099c63b406d84ce076a016c03b000a006c0d1805504a603ac2fe80290c8200dc82b802f005900de067803680c70b0400dc06f005606fc036800f00760014084801b04a6012401d816d013612b406481008037094c01d801b1bb6001403e806300a901f600282530076))) (q (ReplayFast.packedGroup 4 0x9d400f816d0002003c00b8d8d00ce0064010800d054200bc00181e904b201a4004821b048a12bc251842b063a2f04054840f01b61cfa004c00f00120a2403b86df01023c4c0c885110d1600ac5b3401f8002006401081d500fe029c0b6804300d1004e00b8011005e01ac0b681e918d6003c0de8095002e01ac0d783a1016200945d7887f12ed00460b681e90045001e00b8005005e007c014813b006206fc0198db1000e09e400b4007802e003c019813b006a0044003805104aa004a01ac017006604ec0df800304260bec09382ed14be0842019c001047500c637b80030a4205c2014c001000a007c11d8017005201ac0df800f00320194010821c805300a401780030066005c018800f002e045c3a6883d037e0a8400c837f00c900ce00b800f005e06bc0558579000606f401981170e9e1d4c745924b20124354751815302921a6432f80831f320254029808f0072089c3458bea8067005c001803181ca2f22014c3ef07922a943dc87bb107a082c3a98e8b268600a4401401f802e007c8ca8ab4805f000427280f0803f000c5684005803e001437b8354800b007c017801700060014592402f802e0fec9e980e307ae1dac86f90e112d61d4c74580298cea19bc00b8ea30d0a034200fc01f004f02dc576401f800602dc00b8c371672) (q (ReplayFast.packedGroup 2 0x1c6c04e40018006005c0008005040e01a400a823b003606fc0038009010a41fc0534009802e003c00a800b1e99001e0008017001e01ac103806904b20054635800b1bc208240164005802e0004007820700d20054154801b0039000e0018007000a02dc61b4005800e009c0008005000e08ec1e480110026) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35898 : (runProg 6 (evenMask 217) (s35898,get4 s35898 0) p35898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h80 h87 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s35898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4834 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),Z7607,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z4069,Z182,Z182⟩,⟨Z1025,(R (R Z5053 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1850,(R (R Z6811 u44 44) u108 108),Z1850,Z1850⟩,(R (R (R Z2837 u87 87) u103 103) u120 120)⟩,⟨⟨Z357,Z4343,Z357,Z357⟩,⟨Z1204,(R Z5222 u87 87),Z1204,Z1204⟩,⟨(R u109 Z2110 109),Z7110,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3235 u61 61)⟩,⟨⟨Z512,Z4655,Z512,Z512⟩,⟨Z1400,Z5433,Z1400,Z1400⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7418 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3852,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4897,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5704 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),Z5092,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1917 109),(R (R Z6886 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u62 Z2965 62)⟩,⟨⟨Z386,Z4426,Z386,Z386⟩,⟨(R Z1253 u120 120),Z5262,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2180,(R (R Z7188 u16 16) u80 80),Z2180,Z2180⟩,Z3274⟩,⟨⟨Z548,(R (R Z4720 u56 56) u120 120),Z548,Z548⟩,⟨(R u28 Z1425 28),Z5489,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2412 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,(R (R Z4948 u56 56) u120 120),Z959,Z959⟩,⟨Z1753,(R (R Z5839 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u124 Z2662 124),(R (R Z7779 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4210,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1124,Z5122,Z1124,Z1124⟩,⟨(R u102 Z1974 102),Z6956,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z441 65),Z4476,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1311 28),(R Z5328 u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2230,(R (R Z7294 u16 16) u80 80),Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u28 Z568 28),(R (R Z4764 u56 56) u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5531 u87 87),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2485 u80 80),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z997 28),Z4997,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1817 u103 103),(R (R Z6780 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u62 Z2743 62)⟩,⟨⟨Z308,Z4266,Z308,Z308⟩,⟨Z1151,Z5177,Z1151,Z1151⟩,⟨(R u39 Z2002 39),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z496,(R (R Z4538 u56 56) u120 120),Z496,Z496⟩,⟨(R Z1356 u92 92),Z5372,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩,⟨⟨Z714,Z4800,Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R (R Z5583 u56 56) u87 87) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z7509,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4845 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u87 87),Z5657,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u113 Z2557 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z4082,Z186,Z186⟩,⟨Z1034,Z5061,Z1034,Z1034⟩,⟨Z1857,(R (R Z6822 u44 44) u108 108),Z1857,Z1857⟩,(R Z2916 u61 61)⟩,⟨⟨Z365,(R Z4370 u87 87),Z365,Z365⟩,⟨Z1212,(R Z5230 u87 87),Z1212,Z1212⟩,⟨(R u109 Z2122 109),Z7116,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3244⟩,⟨⟨Z524,Z4671,Z524,Z524⟩,⟨(R Z1407 u92 92),Z5442,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2383 45),(R (R Z7425 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4910,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5734 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7672 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4162,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1102,Z5101,Z1102,Z1102⟩,⟨(R u102 Z1957 102),(R (R Z6902 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u124 Z2986 124)⟩,⟨⟨Z395,Z4442,Z395,Z395⟩,⟨(R u29 Z1267 29),Z5271,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2185 u108 108),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3300⟩,⟨⟨Z555,Z4738,Z555,Z555⟩,⟨(R (R u28 Z1438 28) u60 60),(R (R Z5495 u56 56) u120 120),(R (R u28 Z1438 28) u60 60),(R (R u28 Z1438 28) u60 60)⟩,⟨Z2435,(R (R Z7455 u16 16) u80 80),Z2435,Z2435⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),Z4959,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1765,(R (R Z5853 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u124 Z2674 124),(R (R Z7801 u44 44) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u102 Z286 102),Z4231,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1133,Z5131,Z1133,Z1133⟩,⟨(R u39 Z1980 39),Z7012,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z459,(R (R Z4498 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1322 28),(R Z5339 u87 87),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2236 u108 108),(R (R Z7303 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨Z593,Z4771,Z593,Z593⟩,⟨(R u29 Z1503 29),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,⟨Z1002,Z5007,Z1002,Z1002⟩,⟨Z1822,(R (R Z6785 u16 16) u80 80),Z1822,Z1822⟩,(R u102 Z2779 102)⟩,⟨⟨(R u39 Z320 39),Z4288,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1161,(R (R Z5183 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u39 Z2037 39),(R (R Z7079 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z500,Z4551,Z500,Z500⟩,⟨Z1360,(R (R Z5404 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4809 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5597,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R (R Z7547 u44 44) u108 108),Z2522,Z2522⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4855 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1641,Z5666,Z1641,Z1641⟩,⟨(R u49 Z2577 49),Z7628,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z190,(R (R Z4108 u56 56) u120 120),Z190,Z190⟩,⟨(R Z1040 u92 92),(R Z5074 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1866 u108 108),(R (R Z6856 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z374 u16 16),(R Z4404 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1238,Z5242,Z1238,Z1238⟩,⟨Z2156,Z7147,Z2156,Z2156⟩,(R Z3258 u125 125)⟩,⟨⟨Z539,Z4691,Z539,Z539⟩,⟨(R Z1411 u92 92),(R (R Z5450 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7429 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,(R Z4923 u87 87),Z931,Z931⟩,⟨Z1712,Z5742,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,(R (R Z4174 u56 56) u120 120),Z261,Z261⟩,⟨Z1111,(R Z5109 u87 87),Z1111,Z1111⟩,⟨(R u102 Z1964 102),(R (R Z6934 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z403 u80 80),Z4451,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z7202,Z2189,Z2189⟩,Z3318⟩,⟨⟨Z559,(R (R Z4747 u56 56) u120 120),Z559,Z559⟩,⟨(R u29 Z1477 29),(R Z5514 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2459 u16 16),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),Z4965,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z1783 39),(R (R Z6716 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2687 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z290,(R (R Z4240 u56 56) u120 120),Z290,Z290⟩,⟨Z1139,(R (R Z5144 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u39 Z1987 39),Z7033,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3035 124)⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨Z1341,Z5356,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R Z7336 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3395⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4783,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5567 u87 87),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2509 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩,⟨⟨⟨Z172,(R (R Z4035 u56 56) u120 120),Z172,Z172⟩,⟨(R u28 Z1006 28),(R (R Z5017 u56 56) u120 120),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1830,(R (R Z6792 u16 16) u80 80),Z1830,Z1830⟩,Z2802⟩,⟨⟨(R Z348 u103 103),(R (R Z4300 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1170,Z5196,Z1170,Z1170⟩,⟨(R u102 Z2067 102),Z7086,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z504,Z4568,Z504,Z504⟩,⟨(R u28 Z1365 28),(R Z5419 u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7407 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3465⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4819 u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5607,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R (R Z7551 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z4885 u56 56) u120 120),Z894,Z894⟩,⟨(R (R Z1655 u80 80) u92 92),Z5692,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2588 49),(R (R Z7653 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z4126,Z194,Z194⟩,⟨Z1065,Z5083,Z1065,Z1065⟩,⟨Z1871,(R (R Z6865 u44 44) u108 108),Z1871,Z1871⟩,Z2946⟩,⟨⟨(R Z379 u16 16),(R Z4419 u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5251,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2161,(R (R Z7157 u44 44) u108 108),Z2161,Z2161⟩,(R Z3263 u125 125)⟩,⟨⟨Z544,(R (R Z4696 u56 56) u120 120),Z544,Z544⟩,⟨(R u28 Z1418 28),Z5459,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7433 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4936,Z936,Z936⟩,⟨(R Z1737 u38 38),(R (R Z5770 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2651 u56 56),(R (R Z7769 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z275,Z4188,Z275,Z275⟩,⟨Z1118,Z5115,Z1118,Z1118⟩,⟨(R u102 Z1969 102),(R (R Z6941 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3018⟩,⟨⟨(R u1 Z414 1),(R (R Z4455 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R (R Z5309 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2211 u44 44),(R (R Z7258 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3331⟩,⟨⟨Z563,Z4755,Z563,Z563⟩,⟨(R u93 Z1486 93),(R Z5525 u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2475,(R (R Z7465 u16 16) u80 80),Z2475,Z2475⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4980,Z992,Z992⟩,⟨(R Z1812 u103 103),(R (R Z6741 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7831 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R Z4257 u87 87),Z294,Z294⟩,⟨Z1144,(R (R Z5153 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1996 39),(R (R Z7068 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3079 124)⟩,⟨⟨Z489,Z4527,Z489,Z489⟩,⟨Z1352,Z5366,Z1352,Z1352⟩,⟨(R u45 Z2302 45),(R (R Z7378 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3417⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4788,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z7496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩,⟨⟨⟨Z176,Z4048,Z176,Z176⟩,⟨Z1018,(R (R Z5043 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1840 u44 44),Z6801,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u39 Z2807 39)⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4314 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1174,Z5209,Z1174,Z1174⟩,⟨(R (R Z2081 u103 103) u120 120),Z7092,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3216⟩,⟨⟨Z508,Z4586,Z508,Z508⟩,⟨(R u28 Z1370 28),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3491⟩,⟨⟨Z767,Z4826,Z767,Z767⟩,⟨(R u29 Z1568 29),Z5637,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z7577,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4837,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,Z4070,Z183,Z183⟩,⟨Z1027,Z5057,Z1027,Z1027⟩,⟨Z1851,Z6812,Z1851,Z1851⟩,(R (R (R Z2838 u87 87) u103 103) u120 120)⟩,⟨⟨Z359,Z4351,Z359,Z359⟩,⟨Z1206,(R Z5224 u87 87),Z1206,Z1206⟩,⟨(R u109 Z2115 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3237 u61 61)⟩,⟨⟨Z518,Z4656,Z518,Z518⟩,⟨Z1402,Z5436,Z1402,Z1402⟩,⟨(R u109 Z2362 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R (R Z4900 u56 56) u120 120),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5095,Z1095,Z1095⟩,⟨(R u102 Z1951 102),Z6893,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z2970 u60 60)⟩,⟨⟨Z389,Z4427,Z389,Z389⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨Z2182,(R (R Z7189 u16 16) u80 80),Z2182,Z2182⟩,(R u62 Z3280 62)⟩,⟨⟨Z550,Z4733,Z550,Z550⟩,⟨(R u28 Z1427 28),(R (R Z5490 u56 56) u120 120),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 Z2420 109),(R (R Z7452 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4951,Z960,Z960⟩,⟨(R u102 Z1755 102),Z5842,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2663 124),(R (R Z7781 u44 44) u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u102 Z283 102),Z4211,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1125,(R (R Z5123 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u102 Z1975 102),Z6963,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z446 65),Z4487,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,(R Z5329 u87 87),Z1316,Z1316⟩,⟨Z2231,(R (R Z7298 u16 16) u80 80),Z2231,Z2231⟩,Z3341⟩,⟨⟨(R u28 Z573 28),Z4767,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1500,(R Z5535 u87 87),Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z998 28),(R (R Z4998 u56 56) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1818,(R (R Z6781 u16 16) u80 80),Z1818,Z1818⟩,(R u62 Z2752 62)⟩,⟨⟨(R u39 Z309 39),Z4268,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1154,Z5178,Z1154,Z1154⟩,⟨(R u39 Z2003 39),(R (R Z7076 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z497,(R (R Z4539 u56 56) u120 120),Z497,Z497⟩,⟨(R Z1357 u92 92),(R (R Z5378 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4801,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R (R Z7617 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4094,Z187,Z187⟩,⟨(R Z1036 u92 92),Z5062,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1860,Z6823,Z1860,Z1860⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,(R Z4378 u87 87),Z366,Z366⟩,⟨Z1213,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1213,Z1213⟩,⟨(R u109 Z2128 109),(R (R Z7130 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3246⟩,⟨⟨Z525,(R (R Z4678 u56 56) u120 120),Z525,Z525⟩,⟨(R Z1408 u92 92),Z5447,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7426 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4911,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5737,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z7684,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4168,Z247,Z247⟩,⟨Z1105,(R Z5103 u87 87),Z1105,Z1105⟩,⟨(R u102 Z1961 102),(R (R Z6925 u44 44) u108 108),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 Z2987 124)⟩,⟨⟨Z398,Z4443,Z398,Z398⟩,⟨Z1278,(R (R Z5273 u56 56) u120 120),Z1278,Z1278⟩,⟨(R Z2186 u108 108),(R (R Z7198 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z556,Z4739,Z556,Z556⟩,⟨(R (R u28 Z1439 28) u60 60),(R (R Z5499 u56 56) u120 120),(R (R u28 Z1439 28) u60 60),(R (R u28 Z1439 28) u60 60)⟩,⟨(R Z2456 u44 44),(R (R Z7456 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u87 87),Z4960,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u39 Z1770 39),Z5856,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2677 u120 120),(R (R Z7802 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨Z1134,Z5133,Z1134,Z1134⟩,⟨(R u39 Z1981 39),(R (R Z7017 u44 44) u108 108),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z471,(R (R Z4499 u56 56) u120 120),Z471,Z471⟩,⟨(R u28 Z1323 28),Z5347,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2237 u108 108),(R (R Z7313 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3378⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4773,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5541 u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2506 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,⟨(R u28 Z1003 28),(R (R Z5008 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1824,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1824,Z1824⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z328,Z4292,Z328,Z328⟩,⟨Z1164,Z5186,Z1164,Z1164⟩,⟨(R u39 Z2039 39),(R (R Z7080 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u62 Z3169 62)⟩,⟨⟨Z501,Z4552,Z501,Z501⟩,⟨(R u28 Z1362 28),(R (R Z5408 u56 56) u120 120),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3462⟩,⟨⟨(R Z722 u77 77),Z4812,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1555 29),Z5601,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z7548 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1647,(R (R Z5668 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2578 49),Z7632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z4118,Z191,Z191⟩,⟨(R Z1041 u92 92),Z5076,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1868 u108 108),Z6857,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4406 u56 56) u87 87) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1239,(R (R Z5243 u56 56) u120 120),Z1239,Z1239⟩,⟨(R Z2157 u44 44),(R (R Z7152 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3259 u125 125)⟩,⟨⟨Z541,(R (R Z4693 u56 56) u120 120),Z541,Z541⟩,⟨(R u28 Z1414 28),Z5454,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2394 45),(R (R Z7430 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z4924,Z932,Z932⟩,⟨Z1727,(R (R Z5743 u56 56) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2617 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z264,(R (R Z4175 u56 56) u120 120),Z264,Z264⟩,⟨Z1114,(R Z5110 u87 87),Z1114,Z1114⟩,⟨(R u102 Z1965 102),(R (R Z6937 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2999⟩,⟨⟨(R Z404 u80 80),Z4452,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1292 93),Z5302,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z7224,Z2205,Z2205⟩,Z3323⟩,⟨⟨Z560,Z4750,Z560,Z560⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5516 u87 87),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7462 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z4967 u87 87),Z989,Z989⟩,⟨Z1799,(R (R Z6733 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R (R Z7826 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4250,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1140,Z5147,Z1140,Z1140⟩,⟨(R u39 Z1989 39),(R (R Z7053 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3038⟩,⟨⟨Z483,Z4514,Z483,Z483⟩,⟨Z1342,Z5357,Z1342,Z1342⟩,⟨(R u45 Z2297 45),(R (R Z7355 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3397⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4784,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3686⟩⟩,⟨⟨⟨Z173,(R (R Z4036 u56 56) u120 120),Z173,Z173⟩,⟨(R u28 Z1007 28),(R (R Z5038 u56 56) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1831,Z6793,Z1831,Z1831⟩,(R u39 Z2803 39)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4310,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1171,Z5197,Z1171,Z1171⟩,⟨(R u102 Z2069 102),(R (R Z7088 u44 44) u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z505,Z4572,Z505,Z505⟩,⟨(R u28 Z1366 28),(R Z5420 u87 87),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u45 Z2333 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4821 u87 87),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5610,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z7563,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z905,Z4888,Z905,Z905⟩,⟨(R Z1656 u80 80),(R (R Z5694 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2589 49),Z7656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4128,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6866 u44 44) u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u62 Z2952 62)⟩,⟨⟨Z380,(R Z4420 u87 87),Z380,Z380⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5254 u56 56) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2170,Z7166,Z2170,Z2170⟩,Z3264⟩,⟨⟨Z545,Z4706,Z545,Z545⟩,⟨(R u28 Z1419 28),(R (R Z5460 u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2398 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z4937,Z941,Z941⟩,⟨(R u102 Z1749 102),(R (R Z5775 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2652 u60 60),Z7773,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z276,(R Z4198 u87 87),Z276,Z276⟩,⟨Z1119,Z5116,Z1119,Z1119⟩,⟨(R u102 Z1971 102),(R (R Z6942 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z429 u13 13),(R (R Z4456 u56 56) u120 120),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1307,(R Z5313 u87 87),Z1307,Z1307⟩,⟨(R Z2212 u44 44),(R (R Z7274 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3333⟩,⟨⟨Z564,Z4756,Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z5526 u87 87),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u108 108),(R (R Z7467 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4981,Z993,Z993⟩,⟨(R Z1813 u103 103),(R (R Z6749 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2720 113),Z7845,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R Z4260 u87 87),Z300,Z300⟩,⟨Z1145,Z5156,Z1145,Z1145⟩,⟨(R u39 Z1998 39),(R (R Z7069 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3080 124)⟩,⟨⟨Z491,Z4534,Z491,Z491⟩,⟨Z1353,Z5367,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R Z7379 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4795 u56 56) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5576 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z7500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩,⟨⟨⟨Z177,Z4050,Z177,Z177⟩,⟨Z1019,Z5046,Z1019,Z1019⟩,⟨Z1845,Z6805,Z1845,Z1845⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z2083,Z7094,Z2083,Z2083⟩,(R Z3232 u61 61)⟩,⟨⟨Z509,Z4587,Z509,Z509⟩,⟨Z1374,(R Z5430 u87 87),Z1374,Z1374⟩,⟨(R u109 Z2356 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3493⟩,⟨⟨Z768,Z4827,Z768,Z768⟩,⟨(R u29 Z1569 29),Z5638,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z776 u77 77),Z4842,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1592 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z4074,Z184,Z184⟩,⟨Z1028,(R Z5059 u87 87),Z1028,Z1028⟩,⟨Z1854,Z6813,Z1854,Z1854⟩,(R u49 Z2895 49)⟩,⟨⟨Z360,(R (R Z4354 u56 56) u120 120),Z360,Z360⟩,⟨Z1207,(R Z5228 u87 87),Z1207,Z1207⟩,⟨(R u109 Z2116 109),Z7112,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3242⟩,⟨⟨Z519,(R (R Z4659 u56 56) u120 120),Z519,Z519⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3855,Z35,Z35⟩,⟨Z922,(R Z4907 u87 87),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5713 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7670 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z5097,Z1098,Z1098⟩,⟨(R u102 Z1953 102),(R (R Z6894 u44 44) u108 108),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u124 Z2975 124)⟩,⟨⟨Z391,Z4432,Z391,Z391⟩,⟨(R u29 Z1255 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),(R (R Z7190 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z551,Z4734,Z551,Z551⟩,⟨(R u28 Z1430 28),Z5493,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2421 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,Z4953,Z970,Z970⟩,⟨(R u102 Z1756 102),(R (R Z5843 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 Z2668 124),(R (R Z7797 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z284,Z4216,Z284,Z284⟩,⟨Z1128,Z5126,Z1128,Z1128⟩,⟨(R u102 Z1976 102),Z6979,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z447 65),Z4488,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,(R Z5335 u87 87),Z1317,Z1317⟩,⟨Z2232,(R (R Z7299 u16 16) u80 80),Z2232,Z2232⟩,Z3361⟩,⟨⟨(R u28 Z579 28),Z4768,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u29 Z1501 29),(R Z5536 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,⟨Z999,Z5001,Z999,Z999⟩,⟨Z1819,(R (R Z6783 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨(R u39 Z310 39),Z4270,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1155,(R (R Z5179 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2030,(R (R Z7077 u16 16) u80 80),Z2030,Z2030⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z498,(R (R Z4540 u56 56) u120 120),Z498,Z498⟩,⟨Z1358,(R (R Z5399 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2318 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4802,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),Z5593,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2519 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4849,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u28 Z1624 28),(R (R Z5659 u56 56) u120 120),(R u28 Z1624 28),(R u28 Z1624 28)⟩,⟨Z2575,Z7619,Z2575,Z2575⟩⟩,⟨⟨Z188,(R (R Z4106 u56 56) u120 120),Z188,Z188⟩,⟨(R Z1037 u92 92),Z5068,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,(R (R Z6841 u44 44) u108 108),Z1863,Z1863⟩,(R u113 Z2927 113)⟩,⟨⟨Z369,(R Z4384 u87 87),Z369,Z369⟩,⟨Z1215,(R Z5234 u87 87),Z1215,Z1215⟩,⟨Z2133,(R (R Z7138 u44 44) u108 108),Z2133,Z2133⟩,Z3254⟩,⟨⟨Z529,(R (R Z4679 u56 56) u120 120),Z529,Z529⟩,⟨(R Z1409 u92 92),Z5448,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z4916,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z4171,Z249,Z249⟩,⟨Z1107,(R Z5105 u87 87),Z1107,Z1107⟩,⟨(R u102 Z1962 102),(R (R Z6932 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z400 u80 80),Z4447,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z7199 u16 16) u80 80),Z2187,Z2187⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z557,Z4744,Z557,Z557⟩,⟨(R u29 Z1470 29),Z5502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7458 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u87 87),Z4961,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1773,(R (R Z5859 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2681,Z7808,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4238 u56 56) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1136,(R (R Z5134 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u39 Z1983 39),(R (R Z7018 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z472,(R (R Z4500 u56 56) u120 120),Z472,Z472⟩,⟨Z1327,(R (R Z5348 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R (R Z7325 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3392⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4777,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5546 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨Z160,(R (R Z4033 u56 56) u120 120),Z160,Z160⟩,⟨(R u28 Z1004 28),Z5011,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1825,(R (R Z6787 u16 16) u80 80),Z1825,Z1825⟩,Z2787⟩,⟨⟨Z331,Z4296,Z331,Z331⟩,⟨Z1167,(R (R Z5189 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2048,(R (R Z7081 u16 16) u80 80),Z2048,Z2048⟩,(R u62 Z3173 62)⟩,⟨⟨Z502,Z4564,Z502,Z502⟩,⟨(R u28 Z1363 28),Z5411,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2329,(R (R Z7405 u16 16) u80 80),Z2329,Z2329⟩,Z3463⟩,⟨⟨Z724,(R Z4814 u87 87),Z724,Z724⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z7549 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4864 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5688,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R (R Z7645 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z4119,Z192,Z192⟩,⟨Z1042,Z5077,Z1042,Z1042⟩,⟨(R Z1869 u108 108),(R (R Z6863 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4407 u56 56) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z5246,Z1241,Z1241⟩,⟨(R Z2158 u44 44),(R (R Z7154 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3260 u125 125)⟩,⟨⟨Z542,(R (R Z4694 u56 56) u120 120),Z542,Z542⟩,⟨(R u28 Z1415 28),Z5457,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2395 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z4930,Z933,Z933⟩,⟨(R Z1735 u38 38),Z5746,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,(R (R Z7751 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4176 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1116,(R (R (R Z5111 u56 56) u87 87) u120 120),Z1116,Z1116⟩,⟨(R u102 Z1966 102),(R (R Z6938 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3011⟩,⟨⟨(R Z405 u80 80),(R (R Z4453 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z7225,Z2209,Z2209⟩,Z3325⟩,⟨⟨Z561,Z4751,Z561,Z561⟩,⟨(R u93 Z1484 93),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7463 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z4974 u87 87),Z990,Z990⟩,⟨Z1800,Z6734,Z1800,Z1800⟩,⟨(R u113 Z2713 113),(R (R Z7828 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4251,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1142,Z5150,Z1142,Z1142⟩,⟨(R u39 Z1990 39),Z7056,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3044⟩,⟨⟨Z486,Z4516,Z486,Z486⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨(R u45 Z2298 45),(R (R Z7363 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3399⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4785 u87 87),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5571 u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2511 113),Z7489,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩,⟨⟨⟨Z174,Z4046,Z174,Z174⟩,⟨(R u28 Z1009 28),Z5041,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1834,Z6794,Z1834,Z1834⟩,(R u39 Z2804 39)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4312,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1172,Z5203,Z1172,Z1172⟩,⟨(R u102 Z2071 102),Z7089,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z506,(R (R Z4575 u56 56) u120 120),Z506,Z506⟩,⟨(R u28 Z1368 28),(R Z5424 u87 87),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7410 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3488⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z4822 u56 56) u87 87) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),(R (R Z7571 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,(R (R Z4890 u56 56) u120 120),Z906,Z906⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5698 u56 56) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2590 49),Z7665,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4130,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1077 93),(R Z5088 u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6868 u44 44) u108 108),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u62 Z2953 62)⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨(R (R Z1251 u87 87) u120 120),Z5257,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2171,(R (R Z7173 u16 16) u80 80),Z2171,Z2171⟩,(R u62 Z3267 62)⟩,⟨⟨Z546,(R (R Z4718 u56 56) u120 120),Z546,Z546⟩,⟨(R u28 Z1421 28),Z5468,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2409 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,(R Z4938 u87 87),Z953,Z953⟩,⟨(R u102 Z1750 102),(R (R Z5779 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7776 u44 44) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u102 Z277 102),Z4202,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1121,Z5117,Z1121,Z1121⟩,⟨(R u102 Z1972 102),(R (R Z6943 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1309 28),Z5316,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2214 u44 44),(R (R Z7275 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3335⟩,⟨⟨Z565,Z4757,Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z5527 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z994 28),(R (R Z4987 u56 56) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1814 u103 103),(R (R Z6772 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z303,Z4262,Z303,Z303⟩,⟨Z1146,Z5173,Z1146,Z1146⟩,⟨(R u39 Z1999 39),(R (R Z7070 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z492,Z4535,Z492,Z492⟩,⟨(R Z1354 u92 92),Z5368,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7380 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3451⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4798,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,⟨Z1021,(R (R Z5047 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1847,Z6806,Z1847,Z1847⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z354,Z4324,Z354,Z354⟩,⟨Z1202,Z5217,Z1202,Z1202⟩,⟨(R u45 Z2084 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3233 u61 61)⟩,⟨⟨Z510,Z4588,Z510,Z510⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3495⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4831,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5656,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4078,Z185,Z185⟩,⟨Z1031,Z5060,Z1031,Z1031⟩,⟨Z1856,Z6817,Z1856,Z1856⟩,(R u49 Z2902 49)⟩,⟨⟨Z363,(R (R Z4356 u56 56) u120 120),Z363,Z363⟩,⟨Z1209,(R Z5229 u87 87),Z1209,Z1209⟩,⟨(R u109 Z2121 109),Z7114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3243⟩,⟨⟨Z522,(R (R Z4660 u56 56) u120 120),Z522,Z522⟩,⟨Z1406,(R (R Z5439 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2382,(R (R Z7422 u16 16) u80 80),Z2382,Z2382⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4908,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5733,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7671 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4152,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,(R (R Z5098 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u102 Z1954 102),Z6900,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u124 Z2976 124)⟩,⟨⟨Z392,Z4441,Z392,Z392⟩,⟨(R u29 Z1266 29),Z5267,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2184 u108 108),(R (R Z7192 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z554,(R Z4737 u87 87),Z554,Z554⟩,⟨(R (R u28 Z1437 28) u60 60),Z5494,(R (R u28 Z1437 28) u60 60),(R (R u28 Z1437 28) u60 60)⟩,⟨(R u109 Z2424 109),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3581⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨Z1762,(R (R Z5849 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u124 Z2669 124),(R (R Z7799 u44 44) u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z285,Z4227,Z285,Z285⟩,⟨Z1132,Z5127,Z1132,Z1132⟩,⟨(R u39 Z1978 39),(R (R Z7002 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z455 u77 77),Z4496,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 Z1321 28),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2235,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z2235,Z2235⟩,Z3372⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4770 u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R Z5537 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,⟨(R u28 Z1000 28),Z5005,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1821,(R (R Z6784 u16 16) u80 80),Z1821,Z1821⟩,(R u102 Z2770 102)⟩,⟨⟨Z317,Z4272,Z317,Z317⟩,⟨Z1158,Z5182,Z1158,Z1158⟩,⟨(R u39 Z2035 39),(R (R Z7078 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z499,Z4550,Z499,Z499⟩,⟨(R Z1359 u92 92),Z5402,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4806,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1553,(R (R Z5594 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4852,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1630 u16 16),Z5662,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2576 49),Z7622,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R (R Z4107 u56 56) u120 120),Z189,Z189⟩,⟨(R Z1039 u92 92),(R (R Z5069 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1865 u108 108),(R (R Z6849 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z372,(R Z4395 u87 87),Z372,Z372⟩,⟨Z1218,Z5236,Z1218,Z1218⟩,⟨Z2136,(R (R Z7145 u44 44) u108 108),Z2136,Z2136⟩,Z3255⟩,⟨⟨Z531,(R (R Z4680 u56 56) u120 120),Z531,Z531⟩,⟨(R Z1410 u92 92),Z5449,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z7428 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,(R (R Z4917 u56 56) u120 120),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5739 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,Z4172,Z255,Z255⟩,⟨Z1108,(R Z5108 u87 87),Z1108,Z1108⟩,⟨(R u102 Z1963 102),(R (R Z6933 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2992⟩,⟨⟨(R Z401 u80 80),Z4449,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z5297,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R (R Z7201 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3317⟩,⟨⟨Z558,Z4746,Z558,Z558⟩,⟨(R u29 Z1474 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7460 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z4962 u56 56) u120 120),Z986,Z986⟩,⟨(R u39 Z1782 39),(R (R Z5865 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2682 49),(R (R Z7819 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4239 u56 56) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1137,Z5141,Z1137,Z1137⟩,⟨(R u39 Z1984 39),(R (R Z7021 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z475,Z4511,Z475,Z475⟩,⟨Z1332,Z5352,Z1332,Z1332⟩,⟨(R Z2239 u108 108),Z7335,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3393⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4780 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩,⟨⟨⟨Z161,(R (R Z4034 u56 56) u120 120),Z161,Z161⟩,⟨Z1005,Z5014,Z1005,Z1005⟩,⟨Z1828,(R (R Z6789 u16 16) u80 80),Z1828,Z1828⟩,(R u39 Z2801 39)⟩,⟨⟨(R Z347 u87 87),(R (R Z4298 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1169,(R Z5194 u87 87),Z1169,Z1169⟩,⟨(R (R Z2056 u38 38) u56 56),Z7082,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z503,Z4566,Z503,Z503⟩,⟨(R u28 Z1364 28),(R (R Z5414 u56 56) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2330 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4815 u87 87),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4884,Z883,Z883⟩,⟨(R Z1654 u92 92),(R (R Z5689 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2586 49),Z7652,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z193,Z4124,Z193,Z193⟩,⟨(R u29 Z1044 29),Z5081,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R (R Z6864 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4408 u56 56) u87 87) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,Z5248,Z1244,Z1244⟩,⟨(R Z2159 u44 44),(R (R Z7156 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3261 u125 125)⟩,⟨⟨Z543,(R (R Z4695 u56 56) u120 120),Z543,Z543⟩,⟨(R u28 Z1416 28),Z5458,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7432 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R Z4933 u56 56) u120 120),Z934,Z934⟩,⟨Z1736,(R (R Z5749 u56 56) u120 120),Z1736,Z1736⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7753 u44 44) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z273 u38 38),Z4187,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1117,(R Z5114 u87 87),Z1117,Z1117⟩,⟨(R u102 Z1968 102),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3016⟩,⟨⟨(R u1 Z408 1),(R (R Z4454 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),Z5306,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2210 u44 44),(R (R Z7231 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3328⟩,⟨⟨Z562,(R Z4754 u87 87),Z562,Z562⟩,⟨(R u93 Z1485 93),(R Z5521 u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,(R (R Z7464 u16 16) u80 80),Z2469,Z2469⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z991 28),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1811,Z6736,Z1811,Z1811⟩,⟨(R u113 Z2714 113),(R (R Z7829 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4254,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1143,Z5152,Z1143,Z1143⟩,⟨(R u39 Z1993 39),(R (R Z7061 u44 44) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3051⟩,⟨⟨Z488,Z4525,Z488,Z488⟩,⟨Z1350,(R (R Z5359 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R (R Z7370 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3410⟩,⟨⟨Z671,Z4786,Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5572 u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3694⟩⟩,⟨⟨⟨Z175,Z4047,Z175,Z175⟩,⟨Z1016,Z5042,Z1016,Z1016⟩,⟨Z1837,(R (R Z6799 u44 44) u108 108),Z1837,Z1837⟩,Z2805⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4313 u87 87),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1173,(R (R Z5204 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2074,Z7091,Z2074,Z2074⟩,Z3211⟩,⟨⟨Z507,(R (R Z4576 u56 56) u120 120),Z507,Z507⟩,⟨(R u28 Z1369 28),(R Z5426 u87 87),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2336 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨(R Z750 u13 13),(R Z4825 u87 87),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1567 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z7572,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R (R Z4894 u56 56) u120 120),Z907,Z907⟩,⟨(R (R Z1658 u80 80) u92 92),Z5701,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2591 49),(R (R Z7667 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4136 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),Z5089,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6873,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u62 Z2964 62)⟩,⟨⟨Z385,Z4424,Z385,Z385⟩,⟨(R (R Z1252 u87 87) u120 120),Z5261,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2179,(R (R Z7181 u44 44) u108 108),Z2179,Z2179⟩,(R u62 Z3268 62)⟩,⟨⟨Z547,(R (R Z4719 u56 56) u120 120),Z547,Z547⟩,⟨(R u28 Z1424 28),(R (R Z5469 u56 56) u120 120),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z4947,Z954,Z954⟩,⟨(R u102 Z1751 102),(R (R Z5785 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7778 u44 44) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z281,Z4208,Z281,Z281⟩,⟨Z1122,Z5120,Z1122,Z1122⟩,⟨(R u102 Z1973 102),(R (R Z6945 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z440 65),Z4470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1310 28),(R (R Z5323 u56 56) u120 120),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2215,(R (R Z7277 u44 44) u108 108),Z2215,Z2215⟩,Z3337⟩,⟨⟨Z567,Z4761,Z567,Z567⟩,⟨(R u93 Z1493 93),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,Z4990,Z996,Z996⟩,⟨Z1815,(R (R Z6779 u16 16) u80 80),Z1815,Z1815⟩,Z2734⟩,⟨⟨Z306,Z4264,Z306,Z306⟩,⟨Z1147,(R (R Z5174 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u39 Z2001 39),(R (R Z7074 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3089 124)⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨(R Z1355 u92 92),(R (R Z5369 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7382 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨(R Z696 u13 13),(R Z4799 u87 87),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1531 93),(R Z5580 u87 87),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z7506,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩⟩,⟨⟨⟨Z181,Z4062,Z181,Z181⟩,⟨Z1022,Z5050,Z1022,Z1022⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1203,(R (R Z5218 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u45 Z2096 45),Z7101,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z3234 u61 61)⟩,⟨⟨Z511,Z4651,Z511,Z511⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨(R u109 Z2359 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4833,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5642,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z7606,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35898 ok35898)
