import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1130534362313244752) (lf 57349)) (node (lf 3691372583) (lf 954870336271843392) (lf 134151425392676) (lf 3691372583)) (node (lf 57730333745223) (lf 8855301933377975222302) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 16845438984) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899151881) (lf 3260781) (lf 828737101985349640) (lf 4899151881)) (node (lf 61026049777679) (lf 1008923977362178134) (lf 7969741127546529169444) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 131952938975276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 137998239137806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 1143997876692082712) (lf 8707691942095406694412) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 918817891968008216) (lf 1062957271447273520) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 109963242962996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 11140382747) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 900827139401121836) (lf 9002839851673342902292) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 8855247889082935050268) (lf 8707836089169320017990) (lf 4228243487)) (node (lf 1826971) (lf 131954281152576) (lf 1826971) (lf 1826971)) (node (lf 8523751489) (lf 101165472088112) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1130538761970434152) (lf 1204363)) (node (lf 7046750217) (lf 13422362691) (lf 14496235568) (lf 7046750217)) (node (lf 128106595147973) (lf 8265096195010743402526) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1044920334828765192) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3187075) (lf 7305793433487435923464) (lf 13624500363)) (node (lf 62125695688749) (lf 702645108377616408) (lf 7969876235535350530084) (lf 62125695688749)) (node (lf 16174948557) (lf 900815587817996334) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 1130538755930636302) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190661) (lf 900805692213452828) (lf 130851414065166) (lf 99516071190661)) (node (lf 105565532881048) (lf 112160387203096) (lf 1098997064119550000) (lf 105565532881048)) (node (lf 9076770979996205891734) (lf 8265096207105371308084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 14496235547) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 11678277678) (lf 129752439291926) (lf 972878684850651272)) (node (lf 12953567420) (lf 112160655638556) (lf 12953567420) (lf 12953567420)) (node (lf 8523620447) (lf 117661166649416) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 134150821412912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 11611234443) (lf 954875284275494988) (lf 118760409858116) (lf 11611234443)) (node (lf 128107668906121) (lf 98967589650476) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 16845471756) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758603405) (lf 734173610880778264) (lf 8707800026287440527368) (lf 13758603405)) (node (lf 64325255864357) (lf 7822131139562495524888) (lf 1044926379994775590) (lf 64325255864357)) (node (lf 64327403610133) (lf 8855337970971087274030) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 1130522263658627092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 82473304375316) (lf 47832447000599)) (node (lf 1466523) (lf 9371954879332323426328) (lf 9002902921859335503928) (lf 1466523)) (node (lf 12691760790363645214744) (lf 963880277192015926) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896665) (lf 891802896575283236) (lf 16577896665) (lf 16577896665))) (node (node (lf 990895282651873428) (lf 13087703092) (lf 8707610882799672016918) (lf 990895282651873428)) (node (lf 117111747322053) (lf 9372026939125384740892) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961617) (lf 9371900864724097204300) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424537) (lf 1107986673805738040) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 134149546344456) (lf 4764852231)) (node (lf 130304812884133) (lf 16107462768) (lf 135253889826896) (lf 130304812884133)) (node (lf 59928820162573) (lf 8855301941074556616748) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1130531059214909452) (lf 1925227) (lf 1925227))) (node (node (lf 14026924169) (lf 918823944382414872) (lf 114358605185036) (lf 14026924169)) (node (lf 103915996881045) (lf 95667712540696) (lf 8781623047872106397734) (lf 103915996881045)) (node (lf 134704470204565) (lf 8855401021365870575662) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 882790749182656534) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963857191810515078) (lf 954849988058832926) (lf 129752305074196) (lf 963857191810515078)) (node (lf 499741) (lf 94568469331996) (lf 8560226106682844512324) (lf 499741)) (node (lf 15101272265) (lf 1080987063388209206) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 891803996086911014) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 123156241842230) (lf 8707745990788493377558) (lf 1351843)) (node (lf 127008023060679) (lf 98966650126366) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 9371909876321398472788) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 936857584546742342) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 1130531064315183192) (lf 155655)) (node (lf 1035923583015338118) (lf 1008911880586788928) (lf 107763280150566) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 7896107270340352737310) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 85221278351368) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3285391) (lf 972852292208689160) (lf 110511187370119)) (node (lf 131403384971431) (lf 1144031961552699459) (lf 828752495148138532) (lf 131403384971431)) (node (lf 53331750395977) (lf 8265105209906579554348) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 1130511268139532302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 81373390077966) (lf 46732801155093)) (node (lf 31339772813337) (lf 1143997876691976216) (lf 972886377069330480) (lf 31339772813337)) (node (lf 119311441748119) (lf 9371846808334429126708) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679253) (lf 1269808) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462601) (lf 11544059948) (lf 8560226080294565445652) (lf 101715094462601)) (node (lf 12953575583) (lf 10469425180) (lf 8781713137456840015942) (lf 12953575583)) (node (lf 2056395) (lf 8855392024062220468288) (lf 2056395) (lf 2056395)) (node (lf 7584096321) (lf 108862053597232) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1130538762373087342) (lf 1597587)) (node (lf 3825508361) (lf 954873085252239432) (lf 16375513136) (lf 3825508361)) (node (lf 128107668906183) (lf 9371954882630858309662) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 3416479) (lf 8707745983091911983112) (lf 24740957888517)) (node (lf 4362477613) (lf 85772107743256) (lf 7969885242734605287460) (lf 4362477613)) (node (lf 16175079633) (lf 1080959575597170734) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 738675560972320788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 10469531676) (lf 7231862345302922264590) (lf 117108525670533)) (node (lf 417835) (lf 116558433779736) (lf 1099005860212703280) (lf 417835)) (node (lf 53332287348821) (lf 8855401024664405458996) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 16846225512) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1302683) (lf 1144009973803499566) (lf 6125057705276382412822) (lf 1302683)) (node (lf 581699) (lf 116558702215196) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 7896161336625625464904) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 882806692436803640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 8707538817509052563464) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1144026466477916236) (lf 134153572876356) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 9371756731943835041836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 85221546786828) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 783715955561054232) (lf 8707836055084459556872) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 6420241640352802766872) (lf 7231952430489609371686) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 7896125293534955274286) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856913457) (lf 1098963531162615828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301523) (lf 89620801306654) (lf 6789077440436839301140) (lf 87421443301523)) (node (lf 2056347) (lf 6641539521041959993372) (lf 9002947957855609290808) (lf 2056347)) (node (lf 14564384981) (lf 1008918473160097846) (lf 14564384981) (lf 14564384981)) (node (lf 16577667257) (lf 1130531060825522212) (lf 16577667257) (lf 16577667257))) (node (node (lf 10551960965571011592206) (lf 1080962877555081268) (lf 972859988790083606) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 7822194193255813709854) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095056) (lf 9372026965513663807564) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473693) (lf 936856485035114564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 6789140484234552836104) (lf 9597689991)) (node (lf 1062944631225090188) (lf 17046683715) (lf 135254426697816) (lf 1062944631225090188)) (node (lf 12249124497688531386380) (lf 8265042159511796252716) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726059) (lf 1130534357749841932) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358739894408) (lf 13087473688) (lf 130851279847436) (lf 114358739894408)) (node (lf 9002857885867424759956) (lf 9371729699350954491928) (lf 882806686598234160) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 864790088797044788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1130517865746268182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346069) (lf 1080953531370700830) (lf 6125057704176870785044) (lf 48929945346069)) (node (lf 12685058221) (lf 783712100693688348) (lf 8560262135479863541828) (lf 12685058221)) (node (lf 8265118743802991411352) (lf 7822320312737077985344) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089087) (lf 972868789379727398) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 139646432993334) (lf 9002983967960930648086) (lf 1351717)) (node (lf 963880284776317062) (lf 864777994169139230) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 9371954913417183887446) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 1044943975603830854) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1130538760896692312) (lf 1138821)) (node (lf 3825524773) (lf 1080971125838446656) (lf 129753513033766) (lf 3825524773)) (node (lf 57729259970569) (lf 7896125284738862252062) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 882790748243132424) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490135177) (lf 3195253) (lf 1098953083654111240) (lf 13490135177)) (node (lf 855780147877691534) (lf 1144037461594194016) (lf 1062939679261065252) (lf 855780147877691534)) (node (lf 1513271052884082760) (lf 9371954890327439704108) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8855504637150434525356) (lf 972862741193359374) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190675) (lf 810733699330375708) (lf 675618012652552206) (lf 99516071190675)) (node (lf 4362543157) (lf 8265006119719660945432) (lf 1098987168514752560) (lf 4362543157)) (node (lf 135804250415255) (lf 8855355988668131672116) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662549) (lf 13153894427) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 1008900885470511148) (lf 91269531746326) (lf 119307280490633)) (node (lf 17114325151) (lf 7822284264148849655836) (lf 8707908152260916215888) (lf 17114325151)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 118757658394672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 7305577260705321746440) (lf 1409359877)) (node (lf 7046897713) (lf 1144024267454660680) (lf 114361557975096) (lf 7046897713)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 1107970729612066824) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988683) (lf 3539325) (lf 7674737322161552801800) (lf 11610988683)) (node (lf 3691421747) (lf 6346391613663047041048) (lf 8707836070477622345764) (lf 3691421747)) (node (lf 16309199059) (lf 7896071250339426730030) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 137998641790996) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 747675606690611214) (lf 7822122132367603810436)) (node (lf 1548459) (lf 139648178307096) (lf 7674728341350577111096) (lf 1548459)) (node (lf 53332287348761) (lf 900825483422728246) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 16846274670) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020865789331144716) (lf 864790095440904244) (lf 8560027923010472411158) (lf 10478020865789331144716)) (node (lf 1630403) (lf 139648446742556) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 8855401035659521736776) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 1130517868027969592) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 101164197019656) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 14228676692) (lf 127556637229126) (lf 26941055082509)) (node (lf 15772262603) (lf 1008900880973873196) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 882790748511567884) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480971) (lf 83567380447256) (lf 9076842994153359736840) (lf 10671480971)) (node (lf 101716973740197) (lf 94568200896536) (lf 9002839861568947552294) (lf 101716973740197)) (node (lf 119311307530389) (lf 116559910174766) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194665) (lf 16845553686) (lf 7584194665) (lf 7584194665))) (node (node (lf 118207768879239) (lf 864777994370547742) (lf 91269397528596) (lf 118207768879239)) (node (lf 4362575917) (lf 7895918118056491204636) (lf 9003074058645175894072) (lf 4362575917)) (node (lf 123709622509721) (lf 15033172022) (lf 123709622509721) (lf 123709622509721)) (node (lf 15638143161) (lf 1107975678689460260) (lf 15638143161) (lf 15638143161))) (node (node (lf 105014031999119) (lf 109955995164726) (lf 1098960780235505686) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 9371720695450234617886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 123159664394326) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 1044942876092203076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 9002749773083725561864) (lf 10134610055)) (node (lf 1433647) (lf 1008922875703066708) (lf 130857722298476) (lf 1433647)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1130538755796418572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 963859940656201752) (lf 9002749775282748817420) (lf 1204243)) (node (lf 31339772698647) (lf 7527082313574408159256) (lf 1062950674377408560) (lf 31339772698647)) (node (lf 52232775720983) (lf 1080962874132054068) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919587536) (lf 1130531059885998102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 1144021518340046878) (lf 8560036929110215540756) (lf 31337759285257)) (node (lf 1564735) (lf 8264925057125391384604) (lf 8707908145663846449220) (lf 1564735)) (node (lf 1827037) (lf 7822338327135587500096) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 1062940781927301158) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125906229502117) (lf 918839882200670272) (lf 101166076067876) (lf 125906229502117)) (node (lf 1646665) (lf 1008893184392478750) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1130480481410842632) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 1130534361642156102) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1130534363923857512) (lf 1138823)) (node (lf 3288653833) (lf 918844280247222339) (lf 12348489776) (lf 3288653833)) (node (lf 57730333745161) (lf 117658348077086) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 936833943771676680) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3211639) (lf 7969822176946659196936) (lf 9597722763)) (node (lf 1071961176664227982) (lf 5829873772398985314328) (lf 8560118002699601379364) (lf 1071961176664227982)) (node (lf 132505178579145) (lf 7896017207143898185774) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 1071941932995690510) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 107212853133340) (lf 9529851918) (lf 117110136283283)) (node (lf 106115288703129) (lf 7822320290746845429784) (lf 1071971067906097200) (lf 106115288703129)) (node (lf 135804116066455) (lf 123157382692916) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 13288824902) (lf 16443547829) (lf 16443547829))) (node (node (lf 972861642219094152) (lf 1144008874291871788) (lf 108861718052886) (lf 972861642219094152)) (node (lf 11806208975238779568176) (lf 109961632350236) (lf 8707908156658962727000) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 112163608428616) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 129752774836272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 82472499068936) (lf 4630683653)) (node (lf 10920940896786848202760) (lf 13690830915) (lf 130854232637496) (lf 10920940896786848202760)) (node (lf 128106595131529) (lf 9371729710346070769708) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 698139315498287116) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 131954482479139) (lf 8781541966586139164680) (lf 10537246853)) (node (lf 16308920467) (lf 7084261376612771282968) (lf 882796790993518630) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 7527172397661583638574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 891797948303196180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309060) (lf 1080953531236483100) (lf 936826793187737614) (lf 7822230220957885309060)) (node (lf 1564843) (lf 9371900836136794882072) (lf 9002893914660080746552) (lf 1564843)) (node (lf 48933972287513) (lf 963875879145439286) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421719) (lf 90170355744804) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 103914386137229) (lf 900827139937992756) (lf 6789149499130388987926) (lf 103914386137229)) (node (lf 46734412161093) (lf 9371900838335818137628) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 123158993305676) (lf 6510338137) (lf 6510338137)) (node (lf 3277077) (lf 1130531062167699512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 118756383326216) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 15033720928) (lf 118761215164496) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 105564659515436) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 936833944040112140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 878307490654584856) (lf 90169349013516) (lf 11745353871)) (node (lf 134702859493557) (lf 9371720692151699734552) (lf 7969930279830390702118) (lf 134702859493557)) (node (lf 134704738771141) (lf 139649654702126) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194609) (lf 85222217875478) (lf 7584194609) (lf 7584194609))) (node (node (lf 7895918115861830975622) (lf 918821190502998046) (lf 108861583835156) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 6420241642551826022428) (lf 8707755023276515573828) (lf 4094074909)) (node (lf 15101272277) (lf 1080980466318344246) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 828753601303609382) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 999903581552459918) (lf 116553870237750) (lf 7305793441184017317910) (lf 999903581552459918)) (node (lf 12027736550504451858498) (lf 8264925058224903012382) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 139653010145376) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1130534361507938372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 7674593206973476683784) (lf 13355901063)) (node (lf 26941189316623) (lf 1080980471888609364) (lf 135255903092846) (lf 26941189316623)) (node (lf 130305886822541) (lf 9371864818334892130348) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 738675560569667598) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 1080953530968047640) (lf 972854491231944716) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 8855247886883911794712) (lf 891820483057057840) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 7822284277342989189172) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 1098963531296833558) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 94568939175980) (lf 1071938082557001748) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 7084360458003596869660) (lf 8560226107782356140102) (lf 8523358271)) (node (lf 1810587) (lf 9371864829330008408128) (lf 1810587) (lf 1810587)) (node (lf 1040497) (lf 1098969578946330662) (lf 1040497) (lf 1040497))) (node (node (lf 1026915284114751620) (lf 12885450816) (lf 118758262374436) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 105563719991326) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 972891879123910736) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 1130537660848177232) (lf 90117)) (node (lf 88859811120685952352403462) (lf 963875884313002048) (lf 135250937036836) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9371810767442782191646) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 738675560167014408) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 882780298319101960) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 1080981569252753494) (lf 8560036937906308562980) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 139649520484396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 828747553117241358) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 9002839847275296391180) (lf 46730922074131)) (node (lf 1515577) (lf 10200989720) (lf 1071964470836232240) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 7822320306140008218676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 11141341222) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 918828887084204067) (lf 9076626827968315326484) (lf 84122774184073)) (node (lf 8523341871) (lf 9371756723147742019612) (lf 8781623065464292442182) (lf 8523341871)) (node (lf 1728715) (lf 139650862661696) (lf 1728715) (lf 1728715)) (node (lf 925793) (lf 138001057775664) (lf 925793) (lf 925793)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1130534364192292972) (lf 1335435)) (node (lf 3825606693) (lf 13423370312) (lf 15570108464) (lf 3825606693)) (node (lf 110514274869385) (lf 8265105202209998159902) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7674728314962298044424) (lf 7453250302387237781643)) (node (lf 4362477615) (lf 7084252369413516525592) (lf 8560172045895129923620) (lf 4362477615)) (node (lf 132506252353737) (lf 11677384750) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735787) (lf 698140415546802196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235077) (lf 900827138327379996) (lf 135249460641806) (lf 117108257235077)) (node (lf 499763) (lf 7822338305145354944536) (lf 1108004263508508720) (lf 499763)) (node (lf 9076798002144061472918) (lf 8855392017465150701620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 14496784472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 237595) (lf 13087653934) (lf 130851950936086) (lf 237595)) (node (lf 12953567416) (lf 7896125283639350624284) (lf 12953567416) (lf 12953567416)) (node (lf 6510338079) (lf 123158724870216) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 138005084799024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 7674521149379438624776) (lf 13221568645)) (node (lf 15772000427) (lf 963882476215304259) (lf 127556503011396) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 7822230229749414133804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 738675560435449868) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758734477) (lf 711652308504789016) (lf 9002947931467330224136) (lf 13758734477)) (node (lf 64325255864341) (lf 8264852997332330070040) (lf 1071947978161651750) (lf 64325255864341)) (node (lf 64327135043605) (lf 9371846805035894243374) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1044920335634071572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47830836371475) (lf 774706001822973982) (lf 6051207677487115059220) (lf 47830836371475)) (node (lf 2056371) (lf 9372026936926361485336) (lf 7969930289725995352120) (lf 2056371)) (node (lf 12691792317210304249880) (lf 1080973869248479286) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577896633) (lf 1130512369127571492) (lf 16577896633) (lf 16577896633))) (node (node (lf 990895282651873420) (lf 954862087988478004) (lf 8781397859094644441110) (lf 990895282651873420)) (node (lf 125908377215173) (lf 6641602572536254922782) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714764496) (lf 8265105227498765598796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375389) (lf 1130538758749208632) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 135249057988616) (lf 2617434119)) (node (lf 130303739076749) (lf 16107044931) (lf 127557845188696) (lf 130303739076749)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1062934733606715404) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 918841536568459288) (lf 118756651761676) (lf 14026907785)) (node (lf 134702322458773) (lf 7895990173451506008088) (lf 9002983976757023670310) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 9371909855430677545006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7583965233) (lf 1130511268676403222) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 963857187447791646) (lf 130851816718356) (lf 1253401)) (node (lf 12953559221) (lf 7895981168451274506268) (lf 8707800059272789360708) (lf 12953559221)) (node (lf 123709622395033) (lf 1144037459110920246) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056427) (lf 1130512369261789222) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 123151745310774) (lf 7674737329858134196246) (lf 1368227)) (node (lf 118210990497927) (lf 8264952079822667284510) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 9371954912317672259668) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 1130517868967493702) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 1130533263338471512) (lf 286727)) (node (lf 126455045701766) (lf 1008911876090257472) (lf 114360350015526) (lf 126455045701766)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 137997836484616) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778629) (lf 3309935) (lf 1044909887320358920) (lf 10268778629)) (node (lf 131403384971407) (lf 1144031966183538774) (lf 891802890870849572) (lf 131403384971407)) (node (lf 62127843418185) (lf 8855401020266358947884) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 891797947900542990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 774704902311346204) (lf 6051198666989325418510) (lf 46732801187861)) (node (lf 4362543159) (lf 105563317338136) (lf 1044943972181000240) (lf 4362543159)) (node (lf 122610110881991) (lf 112162266251316) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 2056240) (lf 7852564565) (lf 7852564565))) (node (node (lf 119307280507017) (lf 11543273516) (lf 9076843000750429503508) (lf 119307280507017)) (node (lf 17114341567) (lf 963856087936057372) (lf 9003074066341757288518) (lf 17114341567)) (node (lf 1663131) (lf 9371900858127027437632) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 138001997414448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1130538762775740532) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 963880284506996808) (lf 16509747248) (lf 7046897701)) (node (lf 119310502125705) (lf 9372026940224896368670) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 1130534357481406472) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3441021) (lf 8781532959386884407304) (lf 42334217805837)) (node (lf 7583703085) (lf 8264843990133075312664) (lf 8560181053094384680996) (lf 7583703085)) (node (lf 1728595) (lf 1144009971319881774) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 747682760227078164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 13087506460) (lf 7305649321597894688782) (lf 117110136348821)) (node (lf 11584834534455200006170) (lf 117657945423896) (lf 1108013059601662000) (lf 11584834534455200006170)) (node (lf 48934106603593) (lf 9371909858729212428340) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390070) (lf 15838961772) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269907) (lf 98966985687092) (lf 738672805482364950) (lf 1269907)) (node (lf 614467) (lf 117658213859356) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 8855392028460266979400) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 1130511270958104632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 90169080578056) (lf 11074183301)) (node (lf 1417261) (lf 1144026463994478659) (lf 135253084520516) (lf 1417261)) (node (lf 8560262142083443753096) (lf 864785690750533676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258185) (lf 137998104920076) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046286980775231620) (lf 810737553325326360) (lf 8781623031379431981064) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 774702702415675416) (lf 7969822193439333613606) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 8265060175009817395246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211025) (lf 1130537656821645332) (lf 7584211025) (lf 7584211025))) (node (node (lf 118207768879251) (lf 86865915330590) (lf 7969669061156398088212) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 711654506655629340) (lf 8707836081472738623544) (lf 9224227824150015983770)) (node (lf 119311441764505) (lf 1080976068271767606) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580633) (lf 1062939682415673380) (lf 16443580633) (lf 16443580633))) (node (node (lf 10551960982613777399830) (lf 1144013272338382900) (lf 1044917583901753366) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 7895981169550786134046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958062288) (lf 123159530176596) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490077) (lf 1130517868833275972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 7969732104954111623176) (lf 10134560903)) (node (lf 1062952877763674252) (lf 17047249022) (lf 129757942218856) (lf 1062952877763674252)) (node (lf 12249124496039062568972) (lf 8855337969871575646252) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943819) (lf 1098963530625744908) (lf 16040943819) (lf 16040943819))) (node (node (lf 13959807116) (lf 954852741401444376) (lf 135249326424076) (lf 13959807116)) (node (lf 9002839869819446395028) (lf 810731499434704920) (lf 891813885987192880) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 918833285130797108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 972862741730230294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301641) (lf 1080950779504255006) (lf 9076536755975767752724) (lf 31337759301641)) (node (lf 12685058205) (lf 7084333436405832597532) (lf 8707836088069808390212) (lf 12685058205)) (node (lf 679963) (lf 8855337980866691924032) (lf 679963) (lf 679963)) (node (lf 8523800687) (lf 1130522264866586662) (lf 8523800687) (lf 8523800687))) (node (node (lf 3557138469) (lf 900825483422752832) (lf 9076770944255903072278) (lf 3557138469)) (node (lf 1035937878814244998) (lf 900806791724974110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 9372026971011221946454) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 1130531063107223622) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1062977065811017832) (lf 1204357)) (node (lf 2617548809) (lf 1144019869408149568) (lf 130853024677926) (lf 2617548809)) (node (lf 57730333810761) (lf 8265060166213724373022) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3277173) (lf 7231952413996934955016) (lf 900803497552822404)) (node (lf 1071961176664260774) (lf 1144046257687216240) (lf 1098968476816900132) (lf 1071961176664260774)) (node (lf 1513271053890756680) (lf 9372026947921477763116) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1080994218401956012) (lf 1044920335231418382) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108257235091) (lf 878300893853155356) (lf 8781325797102559870990) (lf 117108257235091)) (node (lf 35737953542169) (lf 8855301930079440338968) (lf 972891874627551280) (lf 35737953542169)) (node (lf 135804116164807) (lf 9371864822732938641460) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662517) (lf 13154607172) (lf 16443662517) (lf 16443662517))) (node (node (lf 119309428007061) (lf 1008900880973979692) (lf 10066722838) (lf 119309428007061)) (node (lf 1144019871287591070) (lf 7896071240443822080028) (lf 8781695128555888640080) (lf 1144019871287591070)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 138003205521456) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 7674512142180183867400) (lf 4630585349)) (node (lf 7046832137) (lf 1144024264971190339) (lf 118759604551736) (lf 7046832137)) (node (lf 114912455598217) (lf 7895990184446622285868) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1130538755527983112) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 3383707) (lf 7969885227341442498568) (lf 13758472331)) (node (lf 3691405331) (lf 6420178589958019465240) (lf 9002983975657512042532) (lf 3691405331)) (node (lf 14295916691) (lf 8265006131814288850990) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 828747553519894548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309074) (lf 963859940924637212) (lf 7674593210272011567118) (lf 7822230220957885309074)) (node (lf 1548443) (lf 7896161310237346398232) (lf 7969876246530466807864) (lf 1548443)) (node (lf 48934106505241) (lf 918839882200645686) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783975) (lf 16510050422) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279038238836817932) (lf 864790088998453300) (lf 8707601875600417259542) (lf 1279038238836817932)) (node (lf 1663171) (lf 7896161312436369653788) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 9371909869724328706120) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 972878684984377400) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3490135) (lf 107761266884616) (lf 1105927)) (node (lf 59926672416805) (lf 14362632278) (lf 129755660517446) (lf 59926672416805)) (node (lf 13758980235) (lf 1080958476085542956) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1130511268005314572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 107212584697880) (lf 8781713103371979554824) (lf 11745222795)) (node (lf 99517816152213) (lf 7895981166252251250712) (lf 7969876236634862157862) (lf 99517816152213)) (node (lf 134704470319301) (lf 117659421818926) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695761) (lf 738675561106538518) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 878307491057238046) (lf 9932505108) (lf 118208171532435)) (node (lf 4362575901) (lf 8264852999531353325596) (lf 7674737355146901635140) (lf 4362575901)) (node (lf 14564384969) (lf 16107044918) (lf 14564384969) (lf 14564384969)) (node (lf 135256306680024) (lf 91262686642203) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 855771350710796430) (lf 548918) (lf 1107967979624464406) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 783713200205316126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 131955757547606) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 1130531062973005892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 747672308155727880) (lf 11208351879)) (node (lf 26941189349415) (lf 1008922871206674499) (lf 134156257230956) (lf 26941189349415)) (node (lf 130306155323589) (lf 7896125292435443646508) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 698140415144149006) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 747674507178983436) (lf 1543675923)) (node (lf 65424767508519) (lf 98966247473176) (lf 1071957873766367280) (lf 65424767508519)) (node (lf 65426915254343) (lf 1144013269854765108) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990160) (lf 1130533258909286422) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48929945329673) (lf 783720904101576748) (lf 9076545763175022510100) (lf 48929945329673)) (node (lf 4362592311) (lf 8855220867485170778140) (lf 9076843027138708570180) (lf 4362592311)) (node (lf 1810643) (lf 7896125303430559924288) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 1130533259983028262) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125905692565637) (lf 918841539252813888) (lf 107763145932836) (lf 125905692565637)) (node (lf 44535120453701) (lf 1080950779504148510) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 698136016694919176) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 1130537660177088582) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1099005862830047336) (lf 1204359)) (node (lf 7046832167) (lf 918844288233209928) (lf 13153894448) (lf 7046832167)) (node (lf 99135164195684672269221896) (lf 123155906297886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1130517864806744072) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3252619) (lf 8560117987306438590472) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 6346382606463792283672) (lf 8707691955289546227748) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 8264952088618760306734) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574827) (lf 1130534357884059662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 101164599672846) (lf 86321931657349)) (node (lf 12953526453) (lf 7896107267041817853976) (lf 1044953867785797680) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 131953475846196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 16845946950) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878684850667668) (lf 1144021519279570988) (lf 114359276273686) (lf 972878684850667668)) (node (lf 106115624304824) (lf 7822320292945868685340) (lf 8781695132953935151192) (lf 106115624304824)) (node (lf 1008927826794610844) (lf 7822338331533634011208) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 138004547862576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 6124994647185017716744) (lf 4630814725)) (node (lf 1400875) (lf 13691805772) (lf 135252279214136) (lf 1400875)) (node (lf 128107668971721) (lf 810742494550982700) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1130484879725854732) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 734172511369134104) (lf 9002902895471056437256) (lf 11610988677)) (node (lf 1089970077883973778) (lf 7379409281792660979736) (lf 891803990382477350) (lf 1089970077883973778)) (node (lf 1744981) (lf 109962840309806) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1130512368053829652) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 972855590743572494) (lf 1237015)) (node (lf 1564827) (lf 8855401009271242670104) (lf 7674737348549831868472) (lf 1564827)) (node (lf 53332287234073) (lf 1008911876090232886) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310323415) (lf 137999715532836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 121506572181645) (lf 918833290969448500) (lf 7305658333195195957270) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 8855401011470265925660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510288977) (lf 131955086458956) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 1130533261190987832) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 127552476479496) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 15033172035) (lf 127557308317776) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 7822284272944942678060) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 972862741059141644) (lf 15638241481) (lf 15638241481))) (node (node (lf 783713206178758790) (lf 900809545872900120) (lf 9395634188) (lf 783713206178758790)) (node (lf 101716973625493) (lf 783709901670432792) (lf 8781587019075087368230) (lf 101716973625493)) (node (lf 119311307415701) (lf 7896161322331974303790) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 137998776008726) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963857191877664914) (lf 10603749406) (lf 114359142055956) (lf 963857191877664914)) (node (lf 499765) (lf 6641602571436743295004) (lf 8781541999571487998020) (lf 499765)) (node (lf 123709622493337) (lf 1008923970718318646) (lf 123709622493337) (lf 123709622493337)) (node (lf 135255501242552) (lf 1130504672680280102) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 8191210140077751713934) (lf 116561319460918) (lf 7674728322658879438870) (lf 8191210140077751713934)) (node (lf 12027664485213765386246) (lf 9371729702649489375262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 139654083887216) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1098986071620747332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 7969741112153366380552) (lf 13356032135)) (node (lf 61026184060967) (lf 1144030864524427348) (lf 135256305746036) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 116559775957036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 747682759824424974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 1080947480969371672) (lf 1062926485121531916) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9371756720948718764056) (lf 936856480001851440) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 7896071253637961613364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 1130537656955863062) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573011789929414664) (lf 864785697394393132) (lf 7231952420594004721684) (lf 10330573011789929414664)) (node (lf 4228309039) (lf 7379508363183486566428) (lf 8707800060372300988486) (lf 4228309039)) (node (lf 1827027) (lf 116561118134336) (lf 1827027) (lf 1827027)) (node (lf 1040481) (lf 1130537658029604902) (lf 1040481) (lf 1040481))) (node (node (lf 1026919682161262724) (lf 13087801408) (lf 127554355527716) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 7822284265248361283614) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 698140414741495816) (lf 7315726437) (lf 7315726437)) (node (lf 3473719) (lf 1130522267685158992) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 1130538760359821392) (lf 286725)) (node (lf 95668720124038) (lf 963875879145463872) (lf 11140464678) (lf 95668720124038)) (node (lf 57729259986953) (lf 109961766567966) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 747682759421771784) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778631) (lf 3162479) (lf 891787497708060680) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 1080981565829988419) (lf 8707610890496253411364) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 8855392013067104190508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1130504671069667342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 734173611149213724) (lf 8560226075896518934540) (lf 29139004497941)) (node (lf 35737953558581) (lf 1008889885857595416) (lf 1098986069003108400) (lf 35737953558581)) (node (lf 119311441748167) (lf 7896107282434980642868) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 16845684774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 7674737328758622568468) (lf 101715094462613)) (node (lf 8523341855) (lf 864776894657511452) (lf 8707908146763358076998) (lf 8523341855)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 925761) (lf 107762541953072) (lf 925761) (lf 925761)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1130537662727225452) (lf 1597579)) (node (lf 3288637449) (lf 954873083104755784) (lf 15838576688) (lf 3288637449)) (node (lf 128107132035271) (lf 8855401012569777553438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1062934733338279944) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3375485) (lf 7969876220142187741192) (lf 1155085)) (node (lf 7583703087) (lf 7379400274593406222360) (lf 8707745998485074772004) (lf 7583703087)) (node (lf 15101206729) (lf 963865983540707374) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 10403086356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 918820090991370268) (lf 6125057700878335901710) (lf 117110136316053)) (node (lf 516147) (lf 8855355973274968883224) (lf 1062977062656868400) (lf 516147)) (node (lf 9076798001593970114710) (lf 9371900851529957670964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 16846094424) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 1008901984982138926) (lf 134150485868566) (lf 253979)) (node (lf 12953551032) (lf 8855355975473992138780) (lf 12953551032) (lf 12953551032)) (node (lf 8523604055) (lf 131954818023496) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 135250333057072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 7969669054559328321544) (lf 10000375941)) (node (lf 11745452171) (lf 1008918473160097859) (lf 129755526299716) (lf 11745452171)) (node (lf 8560226109437932765320) (lf 8264952087519248678956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 747682759690207244) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 878288798956634136) (lf 9076734907762302648328) (lf 95118293049477)) (node (lf 64324987297813) (lf 8855148807692109463576) (lf 1098969576328527910) (lf 64324987297813)) (node (lf 12544308436063486623812) (lf 112161863598126) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7584211049) (lf 1130531059751780372) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 6124994653782087483412) (lf 47832447049751)) (node (lf 1400987) (lf 6346391615862070296604) (lf 8560226100085774745656) (lf 1400987)) (node (lf 123709622509781) (lf 1144024264971190326) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577798361) (lf 972867689868099620) (lf 16577798361) (lf 16577798361))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 9002758787979561713686) (lf 1302559)) (node (lf 117111478853765) (lf 774706000950558750) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 9371909871923351961676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391773) (lf 891820488761327684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 6125057697579801018376) (lf 4764917767)) (node (lf 846771849111306380) (lf 16107724912) (lf 129756868477016) (lf 846771849111306380)) (node (lf 12249124497688531386436) (lf 109962706092076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960523) (lf 1130533258238197772) (lf 7449960523) (lf 7449960523))) (node (node (lf 9530605704) (lf 10939990040) (lf 127552744914956) (lf 9530605704)) (node (lf 6936804533563976614036) (lf 8264925054926368129048) (lf 8707908129171172032550) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 8855446057362144362542) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 891797948437413910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 134150351650836) (lf 13745439023113)) (node (lf 12953559213) (lf 8855211860285916020764) (lf 9002947964452679057476) (lf 12953559213)) (node (lf 15101272217) (lf 1144046255204073526) (lf 15101272217) (lf 15101272217)) (node (lf 958573) (lf 936839992360697894) (lf 958573) (lf 958573))) (node (node (lf 1400995) (lf 131952334995510) (lf 8560181045397803286550) (lf 1400995)) (node (lf 127008023044231) (lf 8855247890182446678046) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 9372026969911710318676) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 972886381565771846) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 1130534362850115672) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1080969474624847936) (lf 118758396592166) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 9371846796239801221150) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 828747552714588168) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 3342703) (lf 1062924286098276360) (lf 13490004101)) (node (lf 105015105872015) (lf 1080987066810892384) (lf 972867685371478052) (lf 105015105872015)) (node (lf 62128917192781) (lf 9371909854331165917228) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 1130512367651176462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980840614172431630340) (lf 783715955829489692) (lf 6051207674188580175886) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 7822284261949826400280) (lf 1062958370958917680) (lf 35737953558553)) (node (lf 135804250415303) (lf 7896125296833490157620) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 12349300792) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007063) (lf 13087637548) (lf 8781713109969049321492) (lf 119309428007063)) (node (lf 12819226783) (lf 1144000075715231772) (lf 8560262142076933308496) (lf 12819226783)) (node (lf 9224371956932425629850) (lf 8265105220901695832128) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 114359611818032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3342663) (lf 6789032397843495747592) (lf 1089541)) (node (lf 7046733833) (lf 1008916280780783688) (lf 107764488110136) (lf 7046733833)) (node (lf 128106595147913) (lf 7084333445201925619756) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1098963530357309448) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9002893888271801679880) (lf 9887797121270128132100)) (node (lf 7583834161) (lf 8855139800492854706200) (lf 8707755005684329529380) (lf 7583834161)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1130494775867523092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 954852741669879836) (lf 8560027918612425900046) (lf 117110136283269)) (node (lf 1564861) (lf 123155503644696) (lf 1071986461069115440) (lf 1564861)) (node (lf 48934106603545) (lf 9371954894725486215220) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 16846258284) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 98960543236148) (lf 6789140491931134230550) (lf 1269899)) (node (lf 680003) (lf 123155772080156) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 9371900862525073948744) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 891813891691561016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 91268592222216) (lf 13221666949)) (node (lf 26941055131661) (lf 1144026468625399884) (lf 114362497499206) (lf 26941055131661)) (node (lf 5167996939) (lf 900814488306368556) (lf 5167996939) (lf 5167996939)) (node (lf 7584161865) (lf 828747552983023628) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 878300893584719896) (lf 9002983960264349253640) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 7379472332187444281368) (lf 8560118003799113007142) (lf 93091568025196665124454420)) (node (lf 12544308436063486509076) (lf 8855355985369596788782) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7584210993) (lf 1130538756333289492) (lf 7584210993) (lf 7584210993))) (node (node (lf 87421443301511) (lf 107212987351070) (lf 9002686729286012026900) (lf 87421443301511)) (node (lf 1548349) (lf 7084261378811794538524) (lf 9002983986652628320312) (lf 1548349)) (node (lf 123709622509769) (lf 1144026463994478646) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443580601) (lf 1071946881670430756) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960982613777399822) (lf 1144013269854871604) (lf 1062931982679670806) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 8264916051025648255006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709823844560) (lf 131955623329876) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522845) (lf 972885282054144068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8560027915313891016712) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 963886874261880899) (lf 130857453863016) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 9371846803936382615596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040943787) (lf 1130537656284774412) (lf 16040943787) (lf 16040943787))) (node (node (lf 13959807112) (lf 954846689523949592) (lf 738667307924226060) (lf 13959807112)) (node (lf 9002857884217955877012) (lf 7084360455804573614104) (lf 972878680487821360) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 12080037940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587536) (lf 1130522263792844822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48929945346057) (lf 1080971123556745246) (lf 747678905225494548) (lf 48929945346057)) (node (lf 12684992669) (lf 95667980976156) (lf 8781623064364780814404) (lf 12684992669)) (node (lf 614427) (lf 9371846814931498893376) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 1044926383417786406) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274414894044026257412) (lf 900827140743299136) (lf 91270471270436) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 918821190502891550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 9372026976508780085344) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1130533262130511942) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1130533264412213352) (lf 1335429)) (node (lf 7046750245) (lf 1144019866924638272) (lf 134151559610406) (lf 7046750245)) (node (lf 48933703852041) (lf 9371864810638310735902) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 891797947497889800) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3309941) (lf 7305739390291907379208) (lf 1138699)) (node (lf 1071952929991475342) (lf 1144046255204073539) (lf 1107975676205858852) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 7379508373079091216430) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1067481769849749676) (lf 1130531059349127182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 89620667088924) (lf 90169483231246) (lf 99516339626131)) (node (lf 3825639449) (lf 7527172385566955733016) (lf 1044949469739221040) (lf 3825639449)) (node (lf 135804116164759) (lf 116560312827956) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 16845930564) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007049) (lf 1080958479508570156) (lf 101165136543766) (lf 119309428007049)) (node (lf 1581121) (lf 8265006121918684200988) (lf 9076843033735778336848) (lf 1581121)) (node (lf 14832804045) (lf 9371954901322555981888) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 127553751547952) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 8559955857719852957704) (lf 1409392645)) (node (lf 7046897673) (lf 1144024269602144328) (lf 127555697705016) (lf 7046897673)) (node (lf 128107668906181) (lf 8264925065921484406828) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3441023) (lf 8560181037701221892104) (lf 95118293049483)) (node (lf 12148170899) (lf 6641539518842936737816) (lf 9003074047650059616292) (lf 12148170899)) (node (lf 16309215443) (lf 8855301942174068244526) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 1130504671472320532) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230218758660702340) (lf 963856087936163868) (lf 7969741115451901263886) (lf 7822230218758660702340)) (node (lf 2056381) (lf 8265096191712208519192) (lf 8560172056890246201400) (lf 2056381)) (node (lf 53332287332425) (lf 12885426230) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783959) (lf 16846340214) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279055281468424212) (lf 900818892459933748) (lf 9076536757075279380502) (lf 1279055281468424212)) (node (lf 1728707) (lf 8265096193911231774748) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 8855446071655795523656) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 1130522266074546232) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 108860778528776) (lf 1006706695)) (node (lf 59926672416781) (lf 14362001475) (lf 130855172161606) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 1144008871808253996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 891797947766325260) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 864780748853870616) (lf 9003074032256896827400) (lf 10671480967)) (node (lf 103916265447589) (lf 8264916047727113371672) (lf 8560172046994641551398) (lf 103916265447589)) (node (lf 117112149942421) (lf 123156980039726) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 747682760361295894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532423) (lf 900806791725080606) (lf 101165002326036) (lf 118208171532423)) (node (lf 532541) (lf 8855148809891132719132) (lf 7969885260326791331908) (lf 532541)) (node (lf 14564384921) (lf 17046683702) (lf 14564384921) (lf 14564384921)) (node (lf 135256306679992) (lf 91269867372582) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 999886538786652302) (lf 1597494) (lf 7969822184643240591382) (lf 999886538786652302)) (node (lf 1630279) (lf 7084333437505344225310) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 139652339056726) (lf 843811) (lf 843811)) (node (lf 3473695) (lf 1062957274601717828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 6789149491433807593480) (lf 13355835527)) (node (lf 26941189349391) (lf 1008922877850550356) (lf 135255768875116) (lf 26941189349391)) (node (lf 114912724033677) (lf 8265060173910305767468) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 1130485979371716622) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 7969741114352389636108) (lf 10134659219)) (node (lf 65424767508503) (lf 7896017195049270280216) (lf 1098979471933243440) (lf 65424767508503)) (node (lf 48934106488855) (lf 7527136372163099492404) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124957392) (lf 1071941933532561430) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 48932092846101) (lf 878297596391964716) (lf 828743699055116308) (lf 48932092846101)) (node (lf 4362592303) (lf 9371729701549977747484) (lf 8781713136357328388164) (lf 4362592303)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 1071947981182058534) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 810742502000967812) (lf 12885426211) (lf 108862657576996) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1144001175226859550) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 1130481580922486792) (lf 1597603) (lf 1597603)) (node (lf 3359031) (lf 1107994370387132486) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1130537662458789992) (lf 1335431)) (node (lf 3825524745) (lf 13422362659) (lf 13288128560) (lf 3825524745)) (node (lf 114912455614661) (lf 131951999451166) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 972862740790706184) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3342711) (lf 8707691939896383438856) (lf 11476787339)) (node (lf 3288719405) (lf 6420169582758764707864) (lf 9002839860469435924516) (lf 3288719405)) (node (lf 132506252353741) (lf 9371756733043346669614) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 1130537656418992142) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 107761669537806) (lf 99516339658901)) (node (lf 12416622745) (lf 8855337958876459368472) (lf 1062968266563715120) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 139650057355316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 13959913552) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7969822186296669536392) (lf 900815593925050414) (lf 118757322850326) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 8855337961075482624028) (lf 8781713147352444665944) (lf 106115624304824)) (node (lf 1826911) (lf 8855355999663247949896) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 130852286480432) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 675614714117668872) (lf 9463472261)) (node (lf 3154485291) (lf 954875282128011340) (lf 108864805060676) (lf 3154485291)) (node (lf 119311039013001) (lf 7084360466799689891884) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 698140415009931276) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 702645109250031640) (lf 7969930263337716285448) (lf 13758472325)) (node (lf 1482805) (lf 7526983234382605828120) (lf 936839987327270950) (lf 1482805)) (node (lf 64327403610181) (lf 7822320302841473335342) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 936833944576983060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 1144000075715338268) (lf 8781587005880947834894) (lf 30238650343447)) (node (lf 2056383) (lf 9371909843336049639448) (lf 8560181064089500958776) (lf 2056383)) (node (lf 12691792317210438565960) (lf 1080969471201902646) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365782) (lf 828752501791981604) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 846763051944411276) (lf 12080930868) (lf 7674593214670058078230) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 9371909845535072895004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 139651667968076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375385) (lf 1071957876786708536) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 129751499767816) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 15033983072) (lf 129756331606096) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 7896071249239915102252) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 1130522263121756172) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722761) (lf 900803493190197272) (lf 107761535320076) (lf 9597722761)) (node (lf 134702591025317) (lf 7379481339386699038744) (lf 8560262118987189125158) (lf 134702591025317)) (node (lf 134705007206597) (lf 8265096203806836424750) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161873) (lf 828747553654112278) (lf 7584161873) (lf 7584161873))) (node (node (lf 963853893275631750) (lf 13087522846) (lf 118757188632596) (lf 963853893275631750)) (node (lf 4094009373) (lf 774704901438930972) (lf 9002902928456405270596) (lf 4094009373)) (node (lf 14564368585) (lf 1080981565829988406) (lf 14564368585) (lf 14564368585)) (node (lf 134155989614776) (lf 882796796832153638) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 303139) (lf 117653516083254) (lf 7969876227838769135638) (lf 303139)) (node (lf 12027736542807803314182) (lf 810734797969588254) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 8265105231896812109908) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 1130537660042870852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 8560036922513145774088) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1144030862041055299) (lf 747687701318516772) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 117659287601196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1130494775464869902) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 1080971123154092056) (lf 1098955282677366796) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 864774695634255896) (lf 972885277557686320) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 8265006135112823734324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1107970730551590934) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560988180) (lf 864785690951942188) (lf 7305739396888977145876) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 98966515908636) (lf 9002947965552190685254) (lf 4228309023)) (node (lf 1827019) (lf 117660629778496) (lf 1827019) (lf 1827019)) (node (lf 1040449) (lf 1107976778201088038) (lf 1040449) (lf 1040449))) (node (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 129753378816036) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 7896071241543333707806) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130485978969063432) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 1130531063778312272) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 1044953871208480856) (lf 90119)) (node (lf 126455515504802) (lf 963877535526600768) (lf 101166210285606) (lf 126455515504802)) (node (lf 48933703852101) (lf 7822320294045380313118) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3244399) (lf 936823494652854280) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 1080981571400237142) (lf 9002758795676143108132) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 9371900847131911159852) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 882790748645785614) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190542357) (lf 711654507528044572) (lf 8707836057283482812428) (lf 46731190542357)) (node (lf 3825655861) (lf 1080947480969265176) (lf 936857579513495600) (lf 3825655861)) (node (lf 135804250415315) (lf 8855337974269622157364) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 393243) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507029) (lf 918841537910636588) (lf 8560181044298291658772) (lf 119307280507029)) (node (lf 12953575599) (lf 918820090991263772) (lf 8781695123058330501190) (lf 12953575599)) (node (lf 1728667) (lf 8265096213702441074752) (lf 1728667) (lf 1728667)) (node (lf 794689) (lf 138001863180336) (lf 794689) (lf 794689)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1130537662861443182) (lf 1335443)) (node (lf 7046832165) (lf 954873077803057219) (lf 15972810800) (lf 7046832165)) (node (lf 114912455614601) (lf 9371909846634584522782) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1130533257969762312) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3391869) (lf 8560172030501967134728) (lf 24740957888523)) (node (lf 62126769446959) (lf 7526974227183351070744) (lf 9002893903664964468772) (lf 62126769446959)) (node (lf 16174948553) (lf 1008901980485500974) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 16845537300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626117) (lf 10940022812) (lf 6789140487533087719438) (lf 99516339626117)) (node (lf 516123) (lf 9371864807339775852568) (lf 1071984262045827120) (lf 516123)) (node (lf 1777753) (lf 8265105214304626065460) (lf 1777753) (lf 1777753)) (node (lf 65427854778423) (lf 15570526312) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1286299) (lf 1008901980485607470) (lf 135249997512726) (lf 1286299)) (node (lf 565315) (lf 9371864809538799108124) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 139651399532616) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 138005219033136) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 8559964864919107715080) (lf 11074117765)) (node (lf 15772016811) (lf 1080976073842098252) (lf 130855037943876) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 8855247897879028072492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1130494775330652172) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 774708756306296856) (lf 8560262102494514708488) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 9371657641756916432920) (lf 1107976775717486630) (lf 93089501971846011145191444)) (node (lf 12544182333624451366932) (lf 7822338317239982850094) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129856913489) (lf 1130533258775068692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 810734798842003486) (lf 675621311187435540) (lf 84023517546404981246148614)) (node (lf 2056363) (lf 6420178592157042720796) (lf 8707800052675719594040) (lf 2056363)) (node (lf 119311441764553) (lf 963882476215304246) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577798329) (lf 1044925283906158628) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551816850382935736334) (lf 1008905279020490804) (lf 828744798566744086) (lf 10551816850382935736334)) (node (lf 125908377247941) (lf 7084324430306089467934) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095064) (lf 9371954907919625748556) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 1130512371275055172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 738665108900970504) (lf 4765048839)) (node (lf 1062952877763674276) (lf 17046986878) (lf 130856380121176) (lf 1062952877763674276)) (node (lf 12248998395249496195084) (lf 7896107278036934131756) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040960235) (lf 1071941932861472780) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358739894408) (lf 10201096216) (lf 129751768203276) (lf 114358739894408)) (node (lf 9002857885867424759972) (lf 8855220865286147522584) (lf 9003074048749571244070) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 9371954891426951331886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 1130512368188047382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301653) (lf 1008893184392585246) (lf 135249863294996) (lf 31337759301653)) (node (lf 12953559197) (lf 9371720694350722990108) (lf 9076734940747651481668) (lf 12953559197)) (node (lf 14564270233) (lf 109964048269376) (lf 14564270233) (lf 14564270233)) (node (lf 208914994790460) (lf 1130517866820010022) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1466531) (lf 139648916504630) (lf 8560226081394077073430) (lf 1466531)) (node (lf 1035945575462789314) (lf 9371756724247253647390) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 8855446079352376918102) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1130522267014070342) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1130537661385048152) (lf 1106053)) (node (lf 3288653861) (lf 1080969471201927232) (lf 127554489745446) (lf 3288653861)) (node (lf 48933166948361) (lf 112160789856286) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1130504670667014152) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370117) (lf 3482023) (lf 1071931485487235080) (lf 110511187370117)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 1044925280483147812) (lf 131403384938639)) (node (lf 62128917192777) (lf 8855446056262632734764) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 1130517865209397262) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657363) (lf 810737553593761820) (lf 6124994650483552600078) (lf 86321931657363)) (node (lf 3825655833) (lf 7896071238244798824472) (lf 1071965570347876400) (lf 3825655833)) (node (lf 119311441649815) (lf 8265060178308352278580) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 16845832248) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 954857689941966892) (lf 90170020102166) (lf 101715094446217)) (node (lf 17114325167) (lf 105563585773596) (lf 8707836094666878156880) (lf 17114325167)) (node (lf 15101305045) (lf 8855401031261475225664) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 138002668585008) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3375433) (lf 81372987424776) (lf 872488965)) (node (lf 3825606665) (lf 1080973874818842696) (lf 108863999754296) (lf 3825606665)) (node (lf 119311039013061) (lf 7527055302971760164908) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 1130537656016338952) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 3506557) (lf 9076680864566774104072) (lf 10537246859)) (node (lf 1466419) (lf 9371648634557661675544) (lf 8560262117887677497380) (lf 1466419)) (node (lf 14430150867) (lf 7822284274044454305838) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 85222083657748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 954848888547205148) (lf 9002749776382260445198) (lf 6641530511650192507012)) (node (lf 1548467) (lf 131951596797976) (lf 7305793459875714990136) (lf 1548467)) (node (lf 53332287348809) (lf 9372026952319524274228) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783987) (lf 15973179502) (lf 17114783987) (lf 17114783987))) (node (node (lf 1286173) (lf 107214463746100) (lf 7969732112650693017622) (lf 1286173)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 8265105225299742343240) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 1130512370469748792) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 9127198728) (lf 13221798021)) (node (lf 59926403964965) (lf 14227767363) (lf 118760544075846) (lf 59926403964965)) (node (lf 12175328511995280900106) (lf 963864884029079596) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282160193960349040712) (lf 1130504670935449612) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215997189164187654) (lf 89620398653464) (lf 8707908112678497615880) (lf 1215997189164187654)) (node (lf 93091568025198314593222676) (lf 7527046284777389129752) (lf 8707691956389057855526) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 9371864819434403758126) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 10403102742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171548823) (lf 864780749256523806) (lf 90169885884436) (lf 118208171548823)) (node (lf 4362575925) (lf 86871887822876) (lf 8781713129760258621496) (lf 4362575925)) (node (lf 15101272279) (lf 14362001462) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 1098968479434702884) (lf 16443449529) (lf 16443449529))) (node (node (lf 86441664369572064459407374) (lf 105564055535670) (lf 1071939182068629526) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 8855211861385427648542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 139652204838996) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1130522266879852612) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 8707601867903835865096) (lf 13355786375)) (node (lf 1062952877763625100) (lf 963886881576763476) (lf 135255500439656) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 112161729380396) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 1107970729880502284) (lf 15772246187) (lf 15772246187))) (node (node (lf 13959790728) (lf 954870333587488792) (lf 7969732107153134878732) (lf 13959790728)) (node (lf 9002857885867424645268) (lf 7379508360984463310872) (lf 1044936275599491120) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1008905279020384308) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 1044920335768289302) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48932092846103) (lf 1144001175226966046) (lf 6789149498030877360148) (lf 48932092846103)) (node (lf 864795044384964764) (lf 7895990175650529263644) (lf 9002983993249698086980) (lf 864795044384964764)) (node (lf 1558297153620230170) (lf 112163071557696) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 1148555360443678942) (lf 1130531060959739942) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499013) (lf 918839888039215168) (lf 11006246948) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 10603642910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 698134917183275016) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1071965573368102982) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1071984265065775208) (lf 1597573)) (node (lf 3825606695) (lf 1144021520621748288) (lf 135251071254566) (lf 3825606695)) (node (lf 57729796874249) (lf 116558836432926) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1130512367248523272) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3162487) (lf 7674674271766769500168) (lf 1006739467)) (node (lf 1071961176664260750) (lf 1144046259834699888) (lf 7969822192339821985828) (lf 1071961176664260750)) (node (lf 123709085556937) (lf 98967723868206) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080994217999302828) (lf 1130533258372415502) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108525670547) (lf 85766403702812) (lf 91268994875406) (lf 117108525670547)) (node (lf 4362543129) (lf 109961363914776) (lf 1062963868517138480) (lf 4362543129)) (node (lf 135804653068487) (lf 117659824472116) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547861) (lf 13288128539) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 1080971124496269356) (lf 107762206408726) (lf 828746454143238280)) (node (lf 4362543153) (lf 8855301932278463594524) (lf 8781713142954398154832) (lf 4362543153)) (node (lf 14832803997) (lf 9372026958916594040896) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 138004279394352) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 9002677715489687502856) (lf 4630618117)) (node (lf 10920940896786177097736) (lf 13691543628) (lf 129754720993336) (lf 10920940896786177097736)) (node (lf 119310502109321) (lf 8855220876281263800364) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1130481581190922252) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 1597475) (lf 8707754990291166740488) (lf 112710479093899)) (node (lf 16308936883) (lf 711652307632373784) (lf 828753594659766310) (lf 16308936883)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 882790749048438804) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957683957892) (lf 963877533110681628) (lf 891790796242944014) (lf 7822230220957683957892)) (node (lf 1564851) (lf 8855392002071987912728) (lf 8707746009480191049784) (lf 1564851)) (node (lf 53332287332377) (lf 954868679756480566) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 747687708499165220) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281468424204) (lf 900818886352986164) (lf 747680004737122326) (lf 1279055281468424204)) (node (lf 1613893) (lf 8855392004271011168284) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 9372026963314640552008) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 1044936279022436408) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 114358336749576) (lf 1543577607)) (node (lf 59926403915789) (lf 14362894422) (lf 135253218738246) (lf 59926403915789)) (node (lf 1679437) (lf 7527136367765052981292) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1130512367516958732) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222791) (lf 864774695835664408) (lf 6051171644292049518604) (lf 11745222791)) (node (lf 103916265447573) (lf 8855211858086892765208) (lf 8707745999584586399782) (lf 103916265447573)) (node (lf 121510599237781) (lf 131953073193006) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194641) (lf 1130494776001740822) (lf 7584194641) (lf 7584194641))) (node (node (lf 711652314142883974) (lf 900827138461597726) (lf 107762072190996) (lf 711652314142883974)) (node (lf 4094074925) (lf 9371657643955939688476) (lf 8560181070686570725444) (lf 4094074925)) (node (lf 123709622493385) (lf 1008922871206674486) (lf 123709622493385) (lf 123709622493385)) (node (lf 135256306548920) (lf 137999849750566) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 999903581552459926) (lf 116559171977270) (lf 8707691947592964833302) (lf 999903581552459926)) (node (lf 47833655336967) (lf 95668115193886) (lf 47833655336967) (lf 47833655336967)) (node (lf 106994141370981130044981282) (lf 131956428636256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1130533261996294212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 7231871349203642138632) (lf 11208417415)) (node (lf 61026184060971) (lf 1080980469741125716) (lf 134156391448686) (lf 61026184060971)) (node (lf 130306960629957) (lf 8855355984270085161004) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 16845488142) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 828739301008605196) (lf 12013707411)) (node (lf 65424633159703) (lf 8264952076524132401176) (lf 1107986671322202160) (lf 65424633159703)) (node (lf 65426915254295) (lf 105565196386356) (lf 65426915254295) (lf 65426915254295)) (node (lf 132506990739664) (lf 1130534358420930582) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 48932092846089) (lf 810742501865848876) (lf 972858889278455828) (lf 48932092846089)) (node (lf 4362592287) (lf 810733698457960476) (lf 7969930297422576746566) (lf 4362592287)) (node (lf 2056413) (lf 8855355995265201438784) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1130534359494672422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682631049378) (lf 12886237248) (lf 114360215797796) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 7527136360068471586846) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 698139315229851656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 1130538759688732742) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1108013062084804712) (lf 1597575)) (node (lf 7046897703) (lf 13423108168) (lf 13959299120) (lf 7046897703)) (node (lf 119310502125765) (lf 139648580960286) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 1130522262853320712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3449251) (lf 9002839845076273135624) (lf 13624270987)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 7305793448880598712356) (lf 35737416622125)) (node (lf 15101206733) (lf 864786790262161454) (lf 15101206733) (lf 15101206733)) (node (lf 110621361578709332567834670) (lf 1107970730014720014) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117108525703317) (lf 878307490923020316) (lf 118756785979406) (lf 117108525703317)) (node (lf 12953526425) (lf 9371846792941266337816) (lf 1071975465952673840) (lf 12953526425)) (node (lf 9076798002144061571222) (lf 7896161325630509187124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 16846028880) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850667656) (lf 918829992434565166) (lf 127553416003606) (lf 972878684850667656)) (node (lf 106115624304824) (lf 9371846795140289593372) (lf 8781713156148537688168) (lf 106115624304824)) (node (lf 6510338135) (lf 9371864833728054919240) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 138004682096688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 7231799291609604079624) (lf 10000343173)) (node (lf 11745468587) (lf 954875276826345539) (lf 114362363281476) (lf 11745468587)) (node (lf 128107132035209) (lf 7527082324569524437036) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 10403020812) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 878287699444989976) (lf 8560226073697495678984) (lf 11611119757)) (node (lf 64324987412517) (lf 86871619387416) (lf 972868784883105830) (lf 64324987412517)) (node (lf 48933972254741) (lf 7896107279136445759534) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211053) (lf 972862741596012564) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836387863) (lf 1144021518205829148) (lf 8781623034677966864398) (lf 47830836387863)) (node (lf 1466539) (lf 8855446045267516456984) (lf 8707755016679445807160) (lf 1466539)) (node (lf 12691792317210438565912) (lf 13422362678) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577896681) (lf 882795697320525860) (lf 16577896681) (lf 16577896681))) (node (node (lf 990878240020267148) (lf 12080144436) (lf 7969741119849947774998) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 9371954881531346681884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 8855392030659290234956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408153) (lf 1130534360702631992) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 130851011411976) (lf 2617368583)) (node (lf 130303739125925) (lf 16107044899) (lf 130855843250256) (lf 130303739125925)) (node (lf 44535388872717) (lf 8265006130714777223212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 1044920335097200652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026924173) (lf 900827138058944536) (lf 108861046964236) (lf 14026924173)) (node (lf 134702591025301) (lf 7527055291976643887128) (lf 8707836071577133973542) (lf 134702591025301)) (node (lf 121510330671253) (lf 8265105211006091182126) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584161841) (lf 1130504671606538262) (lf 7584161841) (lf 7584161841))) (node (node (lf 963857191877664902) (lf 954852741804097566) (lf 127553281785876) (lf 963857191877664902)) (node (lf 499757) (lf 7527046286976412385308) (lf 7969930296323065118788) (lf 499757)) (node (lf 14564368537) (lf 1144031961552699446) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 1130511269750145062) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 117660831105078) (lf 8560172038198548529174) (lf 319523)) (node (lf 98531217821732469624815622) (lf 7379508364282998194206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 8855401042256591503444) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 1130538759554515012) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3244397) (lf 8707610875103090622472) (lf 1122313)) (node (lf 25841409253391) (lf 1144030866671910996) (lf 6789149506826970382372) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 123156845821996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 85221681004558) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 1144003925751349272) (lf 7305739392490930634764) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 900803493190090776) (lf 1044942872669356080) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 8855301945472603127860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 11007123492) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988168) (lf 878307491996762156) (lf 7674674278363839266836) (lf 10330573028832560988168)) (node (lf 8523341879) (lf 7896017197248293535772) (lf 8560262136579375169606) (lf 8523341879)) (node (lf 2056415) (lf 123158187999296) (lf 2056415) (lf 2056415)) (node (lf 8523751521) (lf 1130538757541249062) (lf 8523751521) (lf 8523751521))) (node (node (lf 1368103) (lf 954868679756505152) (lf 130852890460196) (lf 1368103)) (node (lf 44535120453641) (lf 8265006123018195828766) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 10402988040) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 1062963871671484496) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14641f654dd8b2a139aa6dc63907d70ec403783ea90fb228c43e54d98086183ca23855f0125535e30284c30e1d221e44d8886a9ab095430184632965534e0c894c0a923183ca4854d18b5a1722a48c4db2921200645988010655533e1c583a0a99b03cc0b484bf00720432a65c36905d9532630586670dca1a421edc3a907b5531e2f586b2a98b0ec431c842d07d5225e0f188968a7b060c04944ed8ef614f2274c4e90ae613b2a61c36504c9530601f8092a97f5224a2243d1875e0f42a5ec3dd2977033c3d98826a973165c0df54b78bb61acaa5ac331052152be1d78049295d52ce331867ea963179c2f4802aa95f11e41e754ad8a261632a55c62d07b952a635894a78e5e17da44ec05b291d21be405889c903f228c43785d68f2f1e5c40f54a590561a84432888aa94709ec35054a1874e00cc1df549f8cce1acaa0cc1852831527637286350d6552461d79490a9371b9435954998f8a1f42a4bc247069552560199444a9230134a4854938c76507aa48c43507a1523e1d4862f09e60f7aa46c391291716d40eb548990322092a40c82b2902193aa43c57d08f5521631e873d290717ac35c548190ca21e2a22c3a70c0a12f41df45238762108ca2245218a4215ec29153fd80f64ff2a3fc4af0a3d51f625f83bea8f7186426c9446a8f318bc27c83dea8ef062ca3ac06b012551ce321806f07d951c63b986b88f67226c3d9546f8026003c0ab546d801e05621f3c3b107cd4f8e03a83ea85df1cd40ad42eb85de0cbc17548998b1e16ac2e2489780f64f8a394c11f0b2e139a0bbc5d70e5221bc451889882bf057c8aa81732465057e0b8817722b9056e0af801b02b51cae395889723f608a491a4897845a08d48f8472ba0b64144115904a8c4b18942fe86fb0c9e21cc45088970e5551ae8179061058a412aa34c1e1008e07d257ec315060e0c4457e546781ea04baa32c4a30ac2172a34bc021016e3282349c6970bb61a4aa31c8ad0fc7223c3f154618c3a07f226ac4d50b190766199832d0b5e0762106c38d0419517e07a8158a8bb03d409a545ba62e4c6435e9314a77b06a49de858c8b9b078c322820c8b9717342b885ca916b22d43fcc89f0ff1070e0d381c2a8b316bc2e2545789621c12a2ac8251123228c448545383ca0904015439b870e0e6aa28c01d0bed224e31983dd87520f72444c8891125513e199834504c951360f186410bed142607e85090971208ea20883a8f47208c45087a2a89708fc14854499156211644f8844a88f0ebc21b944580860f42a21c5f70ec21bfc2c643bd874e0ef21ecc3a907b151064508822a87f50fca20920f041e47eaa20c227043647b2a1fd1ef24460854902543d8af2162c23e46fd8ec21bf2a1dc3a70bfe10241de46fd8dfa1632a1cc0f5026150de0eb8391071a1ad2a1ac5b507221dd2a19c595078211f2a18c1a506fa04f40e5542f87161d7c397877283af06a40eb542d8b5a50ae3af838b0ee913fe27f94298f3a1f4a09cc1391b2a1de46c941398f0a1df46f641338266004c09c43a583c2010430d82dd03f50e8e1d2832d07451e4602683cc8f1f00343c8878ea84f19ac22a43ef80f20fbaa12c75f0e5e1dcc2bd87048f83227c3e043ef8762146432183eea847183c1e554218c22197aa0fc1e30415137626984dd0b1908260f1863b041150762ca8480a8371c6c3ac485b804205623cac79510b61502a0cc0f502b91dde3af8776a82f078c1025415875e0784027802aa82712bc2c644778c2a11dc1e548958842502a3dbc23f04c9002600480010f6d221645088848f2f1e5c44a4e999d363a642c654118c3a013c1e7540f90ca207a3dbc10d0f6e1502a06c425281718e4a0247db897e2c6207bc0f706951e6e3cd87daa81300ac051c1ad0145501e444885a87d30ec41f4540587620faaa01c64705254fce0f193f2a7fb0ec49fe53f3841618ec32384468f9f4fcc3e754018cce1ac29ffc75f041a19043228776a7fb191c1f553fb8c8a082a9fcc1e304194fde07a8156a7eb0db40e053f39166219a9f8c129022e00aa091c113024600aa9f7c23f052d07062cb81c0a7db165427253eb87620fba9f4c3b10c8e0fba9efc1a727bd4f9e0f1864704194f961b383a0a7bb206c3d7c89b0f5d4f5e0d393dc8f7322243dc487f913621fa3f9c59108f91ede9eb87b68f431e843f94819914620629f1c64704152136459884ca7c31f144344851909a22cc452479d8f3a2142429c85310d61ff29efc59927bb0d9c0e153db8a824f6640c93d791462162064c59901914f563f7889f0f8d1dc63af8770a7a720644518874a7a3199c34753cf8fde227c45553cd847e0a4a9e5c5d90bb61ac29e4c79f115d4f1e18c93a8a78b07940f3834aa78708fc135486d86e621b29e0c80f0f8b22a43e253bf86d209929dec0fd03ad4eee1d983b50b194ee625684fea76f0ec431f807907d506d60d181b4a76b0dac08e93a49943070c0df836b02690ca61ba837319410a1e143832905f921b615882fc8d6f04940d046b58d6a178c35b478d8f1a21b42eb47e9911e1fa23f3c8b30fcd4ece07a802aa76306a40ec53af895e139a453c8a9114d4eb640693ab91661f3a3ebc86b0fad4ea61b1839aa74f0da413340c9834e03241b681c28f3f1e7c3e541c1834e047c0e053a5834e07029d1c45108f54e8633883450b19) (ReplayFast.packedGroup 6 0x189c1ee8827107e47dc02e83f12a5a47dca97c6e123dd54b62dd8492a7d3178c34645d18c4620ec41f888510ee1a842e8864ea3eb4fa48fa53d3a7a6193a9f4c00300da4fa2a95c3890741000e0019114aa231c6c2714003a3da544402e83f12a56110421c91ef23e647e4030889304f2209c3d980cf0006209440c9445042e47c43a69200aa5747bc10d91faaa4f543c45053dd8c06025c01b8255015a4f741de551180ba5444a1f552584364abaa8fc5910b85544621691f4a9d70cc40e154d98bfa193aa3ec5fb0da6193aa3cc2df09c550ee31f93eaa813205ca208892a7430e44955c5b5276144ae2c8847a914300dca1d405d80ba4aac450912b231d44be30283bea25744ac58b512d97d6302409e8d4097d7050409f8beaa25736840a08d3ea1af4a3427b9294914351f4450875121ad44a602191278c1e0f3a86bd1f128fa5454450805d2556463c8fb952528f6524490082eb229e059c9d048718afa172202ec871032a064402e90d70e96547a86bc19523e2435c8fd510d86ce4e92885c38903a5435e11891ee943f0ad407f405da3ee0174a934a1d99a60514651405d80ba00f4a6c48a1aa2a51e20a1c8a1253249fc10d928880bb4aac8fb951110e206440ca95272a2a017486b9129221a442c893912b028644b43a5912f05d60b0c261855f1a051e2e2cc81be82870194a75405da1b247dc955951110e20644a93951523e6463c04b803708be0e9c02e8da1143a287c511808b010a5024602814323ea1e2c3cc8817105a173aa94c4c31b35549ea8a9525a3ea0fcc8f9552389ca54862c1847caa2f15f42e254eb806e50ec31394ea90e354548fb951110e2545aa87c83f103521c644d806f10e2543c9508409255d546e3ec856eaa235444a8d8191032a51eca8fc2eb1a02547c8f8540983aa15eca04551fa29e0b0c900551d8b5e0752a8dd5152a22545e95595171b415466439864eaa2f47d48fc84f5231d545603783e8a36b1c948da551380de21c2a88c04329b351f430783d10abe53640379478a813074c0ea8337067215f407f9408a9fb16d40ed54d9a8fa21aca3e887128f351e48fb547da3ee5364037947ca9b347dc1f4947c88a7114c0514f439e823d0c2c645cf877a173c1ee52aba55601aca7e801302b94aae04594fca53f53649558409253d543e2098407254553f603594fd012606248f8550d86624e92a85c63f07d9542631386e107ba208e4118492a9fb51dc8fb806b07d247e4a3c91f51b4213cc901950123da085c8f7543b88be50eaa6cc3fd07e64a8aa6ac615079d51f68fd83fd23e951e68fc83fb23e94ffe057802aa7430b0c57952a98b5e4ec2650c635280122ce2c981be915316b42c885c8914715ec27348a191424a3c10b92829143087c118927c913f19049fc489b91364aa41f992a09137101c1fd929e8f730c2c6a1400d8f720032447c64707d921c631c83ec840b01dc102486d834e3282435c43529b121960f193fe90c71d8c9d04861875e53f242fc6c329a921761d49478838f06940e341cd834a07320f6c1dd03d906de0d181b68363068c0d841b3834606ca1ddc3a707752126182886c839f06940e741cb834a072a0e4c1a50391080e0ef820287bf0ea41ef4815881a51f23ffc8150ffd1f6640a87d88f9b20543e6483990d62122405c86b10711e6640587988f6b202c3da47a990161ea2415c865105520de44788368fbf223c3ef47ef913e1fba403c8a9100d1e4e4548792901322cc40447f591661fd241fc89b107d1eb645187ac8f1722843c545d790e2175a2b7c8630add20c6430856e901321742b7480790be15ba227c831089d0cae404832a900b20141954803900e0caa3c9c803065500363c9800c8f171e2c00647998f320032a5cc1a72971541e31f83e6a9570184a5555058b26516244cc545113151ce1d89472913b100c44e53e387624f8a106c1e3041951860f09460a8af1d84a2b4509876a1422449c0671125509e1d994268f230ebc3c84477875e11daa11c3af2845540e03b941ea84318eca1040ff835603fa382c7610e0909260f282488edf1d7c3b747738ebe1dca3bac75f0ee9081e0f1820688ab0ecc22a41bd834e06f20dfc1a7037d07f60f081fc83f707840fd41f783c207da0fcc1e103f10f361d783cc87a70ebc1e946718ec619c21f6c3b107d90aee0f382ba89730ed425c41f583c207d20eac1a903a9076e0d481da83a706a40e943cf875e0f3a1e5c3af0795540603b93fa8a33190c28c54ff80ee524aa1ac75f28694f9e03d93e6a8230ebca08512580c2019c89254fd88ea0f3a102c1e302b6036410254fb895e146aa7cc149005509be068802a84d309a4198826ea9ef108ca0253d9a88a4f642a154f580de4faaa79c6bd0c9d51f601c947ca9e301bca77c63f280953b6333868ca9d752241ee54af8c2a52ba3e5c7cb065621ac40454e980da082e0f186410415539e364864e90df01b49fd47dd90161f723ddc191007e53920a3c2f7028d1cb6021843728ed051e0a3872d10de1eeaa72c06d0125538e0f18645040d1a5e2cc8696a7f7078c9fd48439152210aa3ec3a70bfe51f29e0d3c10731537e1d494de89bf01ec9f444d589be13521dfc3a7077d538631383dc8b9b01dc2e654df89ea0f7aa60c09b0b1952b60c794c08a2f145ca5644d189a2163228cc3b100f2)) (q (ReplayFast.packedGroup 6 0x19ac2c6553b8b2e027c04c858d066a070a096c12d2a7505560a98155005559861228296acbf0ebc1d9847aacbb16cc0a781d4acb716cc0a781d6acb3160c2be851eac8f152cb235657a6c242fc1fc9378a12b0fcc2059094acab15f4240847d009a5802b29c70d0ece5124b2756518a0e1632b27c4ad0a5a1322b26c11d05d559261a8829f2c91592e1c782998e6a16c43b9429585320ce414a54b9823e52e2b15c36b2c55592611e825aac831aacb205647823e1392b22c151033d590e2d69641871e1dd2b1fc593276958f606081beac771594af453c787164f1ab1cc70d059558de25b80feac6b0c7cb0c563380e6505ab18c2a1047a19ec055825aac5f127c2e542c98fde0b22b16c38b073d58ae08e81bcac53185c0fc562786ba56dc38687cd1162584ab12c0f90dfe12e2b11c8010fc20962b10c31b073d587e30b81f6ac3b1e4c3fb82f88fd71f5c3f5428384020a0a9e7d3cf0591586e24e88a8ab57163cad5561986ce0e7ab0bc0c127bd15ae16587ed0fe2200441c856b0991585611e82a104b5584e33e8766ac2315942e5560f8b561722b06c5592bd1582e34486830bed58261b680bf037a043c08d808528a65792a8fc49f2a3d581e05d80b1005558162be8480ac0711f4b00c61507a157fe09284e6abfb16b42e355fb8ff21f4aafcc619079d57de3208206abeb01cc14b55f3903e2092af3c36d2bcd57c62d685c4abdf12cc07f55ed84264b02167c84b0f420b3aaf5c7cd109557a625485caabcf164cacf55e5817e06f413582650236578e30b81faabc30d94ad355df895e1472aeec20105f5576e05f81bcabb3172c236c4a908d9575e2d585510b8d545ea8b8480abab049417455d3863e0e8aae8c2db009607eaae7c0eb01de099403495a4ab9b1a2c061826a90070ac410088030fd20a12adac38d2b69572632183e688db11b41b295c90b1e164c1d183a1067256f4ae648ab856222aaae6cd5306060d9468d82b1175e3734455c35b0e1a042c16587f10fde1e7c45581b10ece0294339826aab9356f423683652b3e533ca958ddb0746572418f8b2eab930d941d083712b5a30742d495c90fa21f1468d835b175e572e08281b4ab9350c40e5813f1ab9571e9e782caab8b0bb419f8266ab870ce413355c18b5a56c2adfc12b274911b623695bd86360e8aaddc67d190156e642284c4ab5b16ac2a785c6ab4f0e1c1d0446d893e11b46dd55958b26443215fc2bf04b911b6640849f094a121c6d28d1b06ae19f4ad38dcd07721c343b388ad106e11b405293d72b29569e6a995a71bb60dfc640867d1a360d5c158849f0d26121c2c795ad06ce070c0e080a5165e0c241d083870712335c60e823d034a16a409e88050656200c3fc87d70fc60be40e7827904b556b668d8357175e56542c795ad2b5716acad555ad8b1e354c6ed867d1ba61c9493a95b10ab215ecad68743074556b627184e7076e0404ad6846cab4f320424f84a5090e16b4ad78da51b762ebcaca8d1b0cfa569cad88dccab4f0ee4adb95a708d956de1ab80ab021606c2ad8c5592b6156d606c92a8ab67156cad8c58f0b8d56be1c593e4ab5b569c0d855ab8a8a171aabdd3cb2af556a63df8178ab4f20dc3e455a58082024aad1c64307d5568622a858cab3f02fc0e147bf8f8a1efaacec4e709c6566e02694d4ab33012c0fa55978c2207da9ebc59327ad56566408dbb01562ebaac9c1f703ea176400793f8ab23164c0e1553d80f20fa22a1c4bf0a86501c01c881d2a794f6e0ba84bf00724f6c1df558f8c22563602081f8aa2710b4a8941bb808a04dc0d381bb0b194ece03893b2ab1703e401555898b5a1dcaac3c07529dd44be261912eab0b1874217886089af01cc26b558390021f8412d54c78bca531aac0c6e90cbd55fe02381f8aafb186c0fb557b8c6a197aab3c61d2acd55860259560aaf316cc9d85577808e03a2170c04b05c207d41b6946685c7012c30d82e303f555d642784faaae701241e655718c3a013c1e9556f8cda0922ab6c58d01f212e2ab5c0f505b604d2ab4c2dd03f5559e02783d08a17142c282858caacb136c3c855638c1e10c4430c04910c110863078420aac31844aafc2db03f5225603d8894aabb01e4a0555578c72555aaadc4510ce1556631c865eaaaf10949f155558c76081a210c421079d554e01795528f4718b402d802f0f460f72aa9c05529561e8e3d18082a9bf0654a6f555188820104a3b554f8c3607eaaa6c5710a3d552e2ec9404aa930da49e15547829603faaa2c06b0312024aaa1c06d2925550630881f8aa7f15ec2e2553d897e0efaa9dc71b09d154e627a83fb07bd54de30e81faaa6b0ce413555338c3a07e2a97c83b09ea1e563ca8828aa5b01040fa54cd80720e9c079800d2999537e2158092a98b01bca62545f823a12161b58599274911fe23f85750909227e34586f084df03d4137945e89af0a3c44f44d189ae134288ac5ff27a6228241dc06529bd000e00191148b9f00dc22f8491107a20ec40c94410b9d52ee03094ab04fa52ea8fac2470bed17462e8849080bb21d43274003a3ea01848fb800300ba54b443783f123f2480c22084370c5e47ec8f983dd0bfe5104439952f0c9d54c6a4083dc89c313841e9552da3ea0f54001806d00ba149ca9683b72926110aa96d52d00ba47cc21c91faaa5b47d4030805d07e2) (q (ReplayFast.packedGroup 6 0x6a431a863b0526036a4bac5e30d29220e375865e90c7186cb36402d9e123cac4ba8333068a09ac01688631106262404685870af2010c01f84e50b16120c4c28255187e118c6388e251d7e266ca778eb89c4b12fc7914c3f80863c4a5afc0970159266e2c58579076e0fd42418c629313218c6ff488386660d141358975005a218c6ff898500863c4c2bc858b0086120c01f804104aa118c4c48ea911063af436d8c77011a318c10783f31d563ae4320966927f1220e23185790b16120c1998341087a53bc6318eb907ee3b0c3a582ed0ea2220a4c4c043008200fc4c481a716be022c5678105020e30fc38d8c709313069c5af83330af20d042c382ed09d630fc0858c70930b162c2bc8def0086010401f84832cea390c1138e5f130a26247e4874b1c7239442bc85871cb6139425f8c70931338e472885790b0e10fc374940d1caa1d2c72d84e50db20fd425f8daa930b38e47218e51066615e41a085871cd60bb42758e3490c738fc016897506660d141358863131226144cd82331d263e6414782191ed9266e119899b1fa2013c710c2251e8d266e1fc86f8930b26141198fe8930b09542c585790c7e501420e8483094e26142318c770daa3c9a4c4c07f01dd260e4c18fe1082a3f924c1c3ff08063fe2441c5790b16120c0d3858709d6220c61f8b5f18e21c340858ec89107118c7e48fa91fb63adc37482c30cee311a431c86300fe59c412a897506660d14135858b035615e42c381ad282a012c3088483045e220cb3684eb04323d747558f7908c6130c638488384323d62431c02d0c6a507a37cc46327b900b64ba8015002e0ccc1a2826b0b16160419d85790682161c43189890526266c1128233045e220c0168f4d202e1be47de48838682161c7218e5f1c9a1be6308863b27f6398a016c5790b1625d42c0858710c60d1419d89890526266c1128233045e38842418297005a005400b833304d61be4793888308c63f24aab8fc49107095463746f98df23f44301885f08c60fe443dc883281e0ef237cc62d07520954331863b1c4a3cf47d486110c06217c23185f710f6260c37c878c9c4b18ec1a0858729fe4fec71286111cc717dcb3687049c4b16041ea85870a4a3cfc7698f5108c613e46394e21802a005c1a08587009e3d1c7378f3c93370d1419d8989052615e42c0858b0b0e218c4ba8015002e0d04731899b076e389411382231c423834737c63b0c1e4fec2fb8e678e9a1c124cdce631bde0954199834504d6162c2bc848313363842731c333068a09ac4ba833b13120a5c2c5857900860104241967501c23f246374e3589860b146214e259c4a013c0218e029c4b38440208f3e931326247128e351c0659c411993f90c763d1a71ace25131259c4112822727f218ec7104e259c7e15e42c589750086120c199834504d62624b3a80431c4a266c79f4e258086089c1078c6f08c63f441048f5c931315e42c581ad03565054241897500820ccc1a2826b131237bc10c8e4527f218ec1198e5e931309544c4899b88c631ba4c4ce1104323d749fc863b130b08cc7e8497586660d141358f7113120ccc1a2826b0356160419d81ad1f1a38d4b3a898512ea0a5c14981e3005638947318e670d86265cb378e5f0eea266c3b587651cde1cfc7354e63875e118c7894e25875e398c7a58fd508be3ffc07082251c4925d6b3a8975035a06a406d81ab035a3a640f19678aceb59dcb3a8e629c6b3e344c48333068a09ac2c581ab067615e40d68483075e00ac0f182931f323a644ba96771c6a398ab3bc25104aa3d2a74cce9904fa09e47ba4e998b1616042bc85871cf609ec74c4f99835a06a406d4f8d93120ccc1a2826b0b1606ac19d8579035a06a47cc8e491f3a3ce47c6825709060ebc01581e305263d544ba828101b639fa4c4c333068a09ac2c581ab0af206b44c48f991c9259f479c82571f1a59dc2414f8d9e72095c0d581ad130a11842318f8d1f0a0ebc01581e30bc23d541e784332cff084c704567d86660d141358f709c6b391471a8e4304f2094c4ba4f71835606b4b3e49899ee20ccc1a2826b035606b44c4825304aa390cb3ec1f903c2177c015498986660d141358988930b06ac0d68985130e00aa7e4cfc908c211747284fc99cb2118c7e44989835606b44c49679931a00aab3bc3af131200aab39d013087259c6b38820f044a3812b38cf370432380a809d013044e086c79b50139e8e083c7b64f7186660d1413581ab035a398c7b8802b03c23d2c12889889ee30ccc1a2826b20263dc4b38820f1e95404e2c581ab0af206b40f1802b075e177c24196731cc6404c0fc8f4aa0270ebc7ea85df0c8209444c3845f1ffe089c80986e9044a197c21f8e24ace715e42c583af090659cc12989872cf259dcb3dc2271cbd59de2bc858b075e120c12989872cf2394422e96771cb159e612983af08c611847e482271fa259de37486d9132d59ce2ef83af2cee09544c3846303f23cfab37c333068a09ac73186491c921bc4b379672acef07e472156739c92086c7224975835606b44ba8973005559be0d581ad03c600ac1d78e512ce659bcb3ac2531c8559ce0f181ab035a08cc6f78041005659c62ef81f8acdf0ec472a83f7094e26023cac4f30f2a523ab36c2dd03ed59ae05581b6acd31aa4a0256678d021a1c2fb56658c2a184c27156638ec6) (ReplayFast.packedGroup 6 0x2cce071802d010e01b4755861703f60b6c5994eaba89e35b430586eb0cbe39562f1868e9667038c016806f00da03844cf85790b0e185c1d281fb09d62ccc3a88d6c966700b4029813b0b02161c28e8e8703be3c8c15e8b331d163f1475c8e55012e5332599cea516663c4a743c5870af213942c0813b0a3a3da47b08f5d1d562cce27a84bf02d22cca73cc61b2ad139663a882e89ca30fe41ee4429a9fe18ec2c0858700f64feca0293eb0852147a722c00f01b5390ea8783bc9c7f3e7410c8f749be73e542028f889b3f0ff4a844d6d9e123c9c10d8f029a8b35147aa82331ed9351610c82211f29336e6618d6d05463d541008d44996b08bc7ac410d803a007c31a8e04801b00340864c638c16197a618c7350a3528de3648a2e930b28dc4c283f7081a3f9251bcfc51fa210047e64985930a3fa24d1c5df0bc200aa4cfc615008610cc6cf402d99b6267c020802d1e12089c77f499f805a3c2410d899b283e3c0a4c2c3f5200d00b6793808d19b63c2401683450666182c375843f0cbe18d431d899b008203841328e99068a0cec1498c3106660cec15582a9074232d2046c08d130a135c07549859e3a336c0468985008226764cd941e930b3c2466d808d130a26740f189a1068a0ccc132858b0af211f4637899f08be28da4cfcfd1044e3cfa4cec24b1ee2267c0f189a1133a268c2048e5f04a23d1a4d1c1e3134226744d18a37acf6390a4d1c25108be3d1c7a695271ef1267e72c825123ed26767d48e50930b524c046400788be001a4bbc1092ca518ce77f82231e1902364c283451c7e3c24016833b0522023474c90130cce5272046cf090c660cec1a28291011a0ccc71f826519b6069c4bb85e912e6243412880ab1e82267ca7b943c92ef3c240468e3f19b626844ce83f12026162c2c085790b0e502c4bb49a1835606b41d78043005526767848633068a02341998e3f04ca336c2c585810af2161c23e9013133a10b44bbc9771ec12676809858b0b0215e42c3940b1be625de1078f428c6738fc3198f08811b38fc784808d0c6739141078e42811b0cec1a289850522162c4d183331c7e099478e8cdb1e1200b42bc8977133a11f4743845f134218cc128808d18c518ce79b91251cf218cc04b8279297926860d581ad146e00aa4cec33b068a0a444bb81ab035a010c4cd802b0bde267474c949b20252676b39899c92ef06ac0d683f31d0e010c4cd802b0bde25dca4d8e9913413a1e79f8e871eba094413c8c30930b38fc7848f8d130a404a4bbc33306820fc41fe83fb2c023d1c80384d909b6094480d8ec305da0b144bb4985805a0ccc1a28e3f04ca336c305898529921b94a1e84390cbd3e361a2833b28f1268e4d18333068a38fc132802d0b1615e41d7847d1e120cec7cc8f8d05253ea61288f3e93470ccc1a28e3f04ca00b42c58579075e11f4784833b0522268c74c8f8da992404a71fcf1d035a06aca0a858b0af211f40f08cdb008200ac7c68f091c7e06b40d581e1008200aca0a8f130af2161c22f83f314363c0c10d82171e4e3c34220956109ca3c8c75284bf14813e361d88f189ee301047b8400787e600dc24885cf107a001c3d680ac9ecb182c7b24f798d9e12427b2c6670dca1a3a73dc7470a3d381630583410b0e199c2fb874d0e8e1c1266dccdb01dd37de372868c9be73d947ae8f3708be09446314cdb9ef2336c7934def845e3eda66dcf8d1e1200b41a283330c161bac7f082651cf637bc66d94b11c2a38a41a2833b0cbe0fc47a58df31f32507c1494cdb9c5206b40d59415068a0cec31d86390c6e266c7028293009609ec66d87511fb5336e6fb8e311c2a38442c085790b0e387428d84e5097e13cc66d4e7b9f523c249f98f8d297618ec31c8e7aa9773ea478493f3068a3e3419d8297005a1bac30594b127f239ee10c8e451eea3d847a58e7aa963109432f4fa9835a06ac19983451fc20994a0a802d0dd6182c1f88fa92ab23fe27d4cf0906660d147f08265005a1bac1f881ad0356505430587510cbe18e41178fad07f23ea2a3cc2931f31503e30593e90cbd4fce19983451fc2099401686eb1f1a06b40d59415068a0cec0d480db0526508421d93f2a80712fc3ca53dd844a08bc79e4fe1805a182c37586930d1e178c7f04fff852e4fe27f0c49b0cbd3f6e706833306760e74366839719693e3601686670dce3e347f08fda9ff33fe420183f91f993fe67e2840f1fc93f86305868e9fb73de47934f8d9ef23e347934fd5a88213bc1ef4f8d9faa1d147c64fd5805a1b9c333858106761dcc7e4c6350d613e3631a802d0cce1b9c199834504ca185c0d681ab282a15e41a0858703521d1c39f84e31f1a07ec1748ebd0d62067c39a81609f1b18d40f0801729513e161a2833b035a06a406d940327c53de678482331bfd17ae2f586949e97025ca5d4ec980c252f275fc7730d610f7e02d83de9d7b06ac0d3804b02613ade333944c9d53085479c4e6f8a4e06ac2bc8587035a3e147358eaf09ca12fc0b488ef11d600aa735c1ab034e15e42c3813128f204ba731c1ab0352143c0ac4e3980b601647c488971ea938d611a822d1f02557c79c4e258c2a10bc6cfc473079d31c625e8794987f3e441d88f89075e3e142c085790b0e1d343a38fa109c63e9428d84bd09e629ba4cdc1ab035a52c24c4c76b1b3d26161a2833b035a)))) (q (q (ReplayFast.packedGroup 6 0x53f217fc301064a0bfa34fc6630d3d083610681d6987f17fc9e9949484c3185c13081f889c3013427049a18bf653ca4cec43929b521ae036886a930b18ec250865e930701ac07a818302b91f6e14085d48f6711cc34647ad80e2036a3d3c0c30d191e3e09e8ece8cc309f466b44798c2a012423c855d07a518ce06e8ffe8c5709f465d45d585ee328a2c5c60b110510a600f9450883b05cc3ed41dd8bfe0ef2086c41d011b11cca0840579e5600be02b89851a8a02340bb802d00f6015c4c2808d02ee00b46a2807300ee0d142c0833b0b0e04341198fe91dde3a4c01781dd052e405c292901f04fa3d02086c057130a35140468177005a01dc086408d811a3e541168f38811b08cc710402f8cce015c1a085871a8a19040469503021a08cc1128fe91d263bbc7a383a900b6185c0bb802d1cbe007c007802f012e51340fd81f905b60b741258ec30e0a059407994e304e2033c3d887b30f5a1e3c41387a716be1754728808308ae3f441f89410821b015c6f98ed91f123e5471c822d0c4e3ce41ee861702ee20b40168e490f52003c01780831c6a0594757408d811a08d41198f80811b37bc7ca40578c16015c0f08177005a007c0868637011a199c37294a8811b02346ff84290b163e741178fbc8b17023402b81771bfe10a4016858b00f6198408686330c5519867c4822f1f5918ce1f894210dd61d144c1462b8c5a023402b81771bfe10a4319802f005a014c1ee882d0f5218ac04146339c9208bc726462b80ae05dc016808d1bfe10a42c5807300f604343198745133a08bc0b58ed888531d1c086c63300ae05dc016808d1bfe10a47d2822f04323f047be810d0c7618aa319c08d00ae05dc016807101c9181e18e815a8853023402b81771bfe00b43038ed91c7a08bc10c8edd1daa043431d807b00e63bd42148ee51ce63bac2018f4a8c0f181c19d85810c6a1ddc02b860b02ee00b400781fb011a37fc31d858b05ba558431a8e3f068a0cec14986390af2161c3a886550636139cb008ff90ed6336a303c05702ee00b400795410c1607ec00f808d1bfe07842c0833b0af20d042c384290a3e181cab0810d05ba1dcc27387050bee1a0c3428c632ae20c743158e3f0ed618cc03a8e8704320bdc7c484f91abd18ce016807d084a03a2315c345067601cc14b82068c0f182c02b8177005a003c0fd801f011a37fc0f0834506760d042c3858b00e6081c14b86670bee1c4c382458b8b1632d47aa458b843208747c0442980ae05dc016800f2a82182c0fd801f0ea2078430583330682161c3a5870505d217dc3418c630aba159c75e4177808e18ca02bc08d134218ec02b8e091c0653fc04682231c1a37ec2c0833b0af2161c3a8874d0e8e147c70e8e2d1c621dcc27b81770dd61b9470c85c31c5216ec3b58de882ef023470e84f70b0215e463181770c0e38620bbc3f1084a10c470a8e1100ca217401d94be80af02344d0863b0b1616042bc858702ee3ce49ee94ff1da6015c3a8874d0e8e147c7a28f4f1ea205b427b842918c60fc4315842508623d0c6388f3e8c573d142c0857923ee181e2e186e30b76379a214cf450b0215e4375865d23ee170c20a85bb1b5d05de11482251f0219840bb81dd868a0ceca7195f527f505de19d85810cc21dd47ce94ff1db2077431d81e30c160d042c38fa508521d34315876b1f1214947d08705075213e437d860702ed198631d81e31c0a1d4461f417782ee2a2c33085f6934359c47aa967f1e71267676e8e831f5a3ecc726816d2aa52226444870e9337036c07347978f2e535a4c2c08d1bfd18ce30b826303f102364c28f0300da0234784802d1cd618ca4c2c08d1e1a085c784408d8b02161c0468163031e06540c48e8b1336078c9fd89a10a3e524c4ce888f130a3b3c78c8f231d4a3c4c799806528052676047899c933702340c481950b02161c4cd8d6d1cf6544a4cdce8b13360374016499b9d1602346b68091031216042c381950a3a0d1419d87470116266c63186e51cdd3a2e0468189032a01a4036806f1ada16042c3851d068a0cec08687471cdf0a6c7378f031d223a2c7fa8fef1fca0a0417b84f719493a4679781a91cfe3a4474f84f505ee353a73fc281143b28745eb4e6f8b020d1419d829b0b0e14747758e731daa3b9477a8efd09e60a04669408d868a0cec2bc8587011a39bc007806900da01ac1488ed51db239cc10d820f04f23bbc7699561074a3ae47518ef909d63b842618cd09cdf02340d581a902ae3b3a735c2631ee10236046800f007a00b2599c13105d9268e0d581ad134502367558b331d320234034806d00de3aa47378751027616042c3851d1cd63a1c10780029cdf0434037806d00d21d1c73f408d9d323aac599813b0b02161c049808d01ba3afc754842d088214747358e870006083c7378f909d7f266c09d83450356160419d8587035a078c9fd93f900560a5c1d885ed0a4a000c78482271e4e1b9475f4e999d562ccc74c80931342078c79b4e9982760d142c0833b0b0e01a4036806f05223aa408687470a4a000c73f820f1d323d847a08f7c9cff160409d85870a4a0cec1a282911cfe3e247aa8f9d1f4a0a047a0c4f919a53aa68098ea89e6f10e4b398ea99f2a3aa47aa4eab9666185c75581f89e3b18f43594eb98af2161c21c96010ea2139a755c263005a021c1a283332b9d) (ReplayFast.packedGroup 6 0x3586acf87c6851734ec3c28d60813b0a2c04e569d84ca5a6e30b9690ad3308fc9e1969784ce011cb4ac61103f55a4e3889456ad2301040fd568f820a4fcab46c61104d158e608596389e4f18ec793568b86b2042c0da4ebd86fa3af2b44c6370e795a1e0279536ad0b1f1c3f782c6ad07006c0975681828a169c17e95fb039559fe3f787d2acfb59f467783111a7559f6183830b19f959ee9ea82caacf31c5c2fb567786c252a4741567584d6099cb39c0472a9d59c61da83af09c53b4e023804505c91ab63568ed2acdf003c098566b86d659aab36c567089557beaf7804105c959ae08e957f2c55405e80b8d3b061e2c42b34c30f2329594e71787651c4d591e3be8c90ac27050409e8c228a8f151c25783c127d95826309868eac0b01dc14a55ff94121df454855f5abf60be2af7c2e52b0607e27fcc5671ff157b6392876ca92f1d8ca4b55cf8b2a0f0427155cb841601dc1484f138ec23c4a105c29704160a42a09c595282555be82d904d042a412a04ec09d2add56fe100916cab531f4cacfc7c102f955feac1957f05c9560e172861b05d1518ea318766a993169c29694c8901719dc3b347e585ce185c7a6456d8fa61f040bc4469807e04c212dc25b2b061f942b6880b08d155a67d2825aaabf15249d7555b8ace19743ae55598b2a11ea0bdc7c70f8205eaaa9c389275155062aa875aa58308ac96054a98f9a52a2a9dc381070630a2832d07520ca08ac83e553983461f2aa99c6a70ee1404e3519012aa4f16142bb84e4a807500c8289207044248d2833c4ad09ff169c27f47bf8f7e060243fc87f251e57b4845487fa0ce0884116927c90ef21fc43b551986a6543e08381b4a94f01a40368290a0e7505c95b42d186d20b44a535067a0ce08548395509820e593aa7ec3d32ae2012413254f98bce17b435854f5802e00a409854f387120e7aa6bc22f046608649665077842e41daa5bd4b70fa5533625a87310e263d3aa64c4ad09fd52fea818f2703a552f62aa8520a9770fdc85854b78f8205faa58d1d10eca4732a54c8b10ecd529e12f834aa12342443b2908ca93b075c03893b0a9370da409380c50379446690291190502489aa4ad4791c1e08c471154799c163e0c11a8f96a8c33e0c7ab821d1c15514619f8264a89f22d417f543da87a08a410e91eca87b4134108904aa807500c10f821d20b5500e907823520994fce1b095a903694f763fa87c28c1318242a153bd80d605729dcd5f729c61dc29d6c29729d20a42955c06d283d47d698f931b0d7a4c72751c6891d4544be29693b8a25304f417e51258b5250c280fc78d2a31406ea7193e7282e01dc29042ff82821c9417f5017862e0c2c58242878b6a50d46f781d727621a64390813b019a0a1a809c6812ab5401e38d8fff824a0baa7fcc65d08913fd6345826898e350d43518c7090cb0e442da88649fdf4adcaaa92ee9fd306340eb4fe583ce3d127f0c30b13c13f6e2b896049fa31d8c121834a9f9b0da40f8871905cd3f163be8dd89f830534a7c4fbd8e4237ba7dbc1492bdd3ece9d681ca9f5b152c25787289f5359247d2c7e30f913e8624c889e9f3b1bec3cb4f998b3616327cac115024e00aa7c8ccdb0e661aac1c78f8d847e3d027c4c15503ad3df61b4833f05a609927bac15d03ad2196432807325553dc62ec94b69edb080418592b69ed30cfc19883451e713d8619f833105cd3d76088802a9eab075c9de815c9ea32c146ad813f17e13d3e15b87048f2f1e5c7394f4d85ce0ba402581f8951f2a3454785f69e8f0adc38994249e8b0ad40154f438aba1d727a0c2931e4e0a5a79fd25b23ee08549054f39a78a47d41a54f3786ee0dcc5f84f2f808e550278cc3751e313c9e039941e9e47197437a4f1986e6329a789c2b7069509b613682ec9e1b0d2c9e282430bed3c0e0f882689dfb4eb41cc4ef98042057277ac6ff0bed3bbe8278ee524093bae22594f508853b9603694169dc302741244ed99bde3c74a1a4ed585a20d2a3bbc5b507221dda769c6af0bed38a62cb8e289d87090caad4ebf8d5a556a72fc36b1cbd3af60a285a703953ae609284e89d5f39240fc8041089509b619f826c8e131c2440f4eab90161f92754c36b27493a8e1b481f1047e099a352c6a50d5217da74fce0d2c11173e1f985ce987f106461f4985887e261220ec40f08393a660d3953a8d2f004434b4e118b2e38426f9c59f1be5268631189a09ca3016c728497786b625da749c4af2c8d3a461ac95ca8f470ffc3d14e8b80ca54e2227c3ab089d3a1e1ae966a9bcf157c6f34e8386c206da731c0791cc539ee20794949ce700e48974e6f86be584a735c36d2b3d397e2cb95be90bb019442e4e5b87124aa2350c6c30c5a09f433186a09c9b0d9c0e044e18c321382724c04f2a6538fe21c9128911f01ec4474e3d809e518271cc3892cb538d69e0966a9c6316bc2ad85c69c5b5044a5782649c534e940e1809927e138860838e1d86c206d270cc47b08fe160c05284eb020206c270ac591093a170a708c12b0e36139a706c0bf2c55382606094b89c0b1aaca1a4e039cba396c2c644ff89fe072a006c097006a00326fdc5a7027e072a6f9c529277137be2da83910ee5379e2b8857b1b5f1c6caff4d6d8e6a1d5a6a2c5990385336e1c786ab0ee132d639994a698e30e442da94350ee61a9ca5343018722)) (q (ReplayFast.packedGroup 6 0x160c2ba84e2a56b34bc3868de4a1ab435495a57798b7647da967d2cf0452087494252cfa536084c96752e7845e08a494852d78b2a138a86ad35104224b9a83fd33704224b5a824c06d27f105be86a90a920de42743c1803b042241fca80904902de4f641fa8897216d4f6625e93d8aeef5dd4959822921994ace3b292b2aeeb1d949a652e38eca4b8abb9d2b104524d2ab37c01b2cdd5dc63a383a2a7530e2c9d4574b86c65d2c1cf536fa6de1d949b550cda1921d94866576d8b1e5db2bb7d3e10b795db6271857b0b8d3e261c48f88a75f163c2a293aeaed70c7caad57559c3a5266a4c81caae373a44a4c8dfaae1b0e3c3b856718c720f9aaf2c359036908260398208839f0e140e7558baeaa104420292f8aa5707d40fb800f0bb2507a6cfc0611b3d3e16ac38f848d2f069c34b54f386fa5c327dbc36729e5044e0898fb69d7f091c75f4e318b1e38c2a88c3652a55535e1a280570ce60ccc135480386f6200a970c36d2bc909be038826ea27f5cc4a6b513b8e3659c409695112b1613a208cc71b078a046427350a5a14a10248635135a5c244d489f827b22754b86970971b257d5da65378a2b0a5228a2803c31d200d5d9e00c800f019529be297853514dd5d967438c4a856b044415a52c9a10e084c95e5077a0ee4b2410c9092a0ef08bc83b5763a1064ae410e92e88b4316842d1859f184d5d8626c82e8aebf0ddc6fd575d89c23d82badc6470bed5d6602483ceaeaf540428d5755a5fe0fe4985461f8e32187aba9c26d0799187e0f8861eae7b4d54852973d218d5d46845908307ee4212ba7c5d907d95d361ae81b4ae970cdc19682e6ae9304740d050e188c64382ba3c0f9026141e6107822520f15cfe0f0973eae8b159c22442d590fe0b547cb8e0b292b08847ab5479a92a51e2ba1d04f244608849024715856e1c52ba0c41126bd5256a4a822f04663ee29aad35526d20fe49bf573f83ca099ab9ec3f721654d56202841126a95ceeab3847e856b12dc15a5739a8220f2c3c8861905d55cde306861105cd5cceb9983ccae6b183c1e84b0f961e2c342988d84961f14dc2948b0e84db013c1364cab870232aa71ac35d055238d2b99c36b024e01240de54d7a51a4afc1099088a0fb535c83e821b046241d283ed4d720fa085c84d45eb8bba17aa7f2c36b1fca0ba417381e11f295cc6b98907b041e41aab98c22504324a02106c6450b9a0832b97c3cf002a17da769ced3019502f605e802aaa8f17842f78694a8af185cac642b5856a551a4bac5d912e91c5638a94568233046401545198eee0e4428c81d69e1b0da47864f5d808a3d72b96c0cb01dd5cae3e28e86a6ef4ddc9c6840521795716151887ea5330da4ae252838c2a0f2a836c337065a0bb276ac03f1eba024a3e7c7cf03950b5616a8ed4a0cb41b494c9283042a08b48325299a0da08d410f9064a50741a4110927ea0db41b4941821104524192941d2cd0426426a836d299250608748365729ae525cac10a822d20f55cae835822125015ca695790c704264b72136c36900920134136462585ee1892b93c5e509715c8e15a9722ae4b185c1755723822203fab90c21123dd5c7e1b581a71e8b4f147a2834aae3b01bc076521384fa09e490952e184fa09e4970571b85024c7a6a2c0c11a895c6698e90f904ae4a32aeec37b2bb95c5e8e4908902ca45dab8ac59f09f53be600c8ef8ae27165c7355711ad16526475e570f8036003c09b427f8702069413f570d8b4e05140e756798e2259e2b85c32d0ee55c2610091b6ae0f0e046fd4285853a0a12b82c26b0096578a142c23d05095c0e724961f28d211fa2b6c2b1020a59fcb7e82130ad95c0608596852d1559fe1588359020a4494b3f82c6adfb0e1409e96fcadff0c0c1d156fdabea449213fd3ab0fea20040e3827f05f15bee15896cca39b4734b0f91aaadf351a4acc81bcadef182c3098754adeb467c36891a09ea3584c7a856cf86fa5b3a749c5971d255bce2cb81c2ade30aec1a556ef8eca4682b76c0c5023606f2b75c3910532057281bc70d021640dab74c38b2d455b9e2d887749deb4eec77a858c857703ec38082baadcb0ac4b40c37d2d014ca63688765265157b61bf87252bda22d4aee56e3a82e3b9403b8196adc3068c0d28b52adbf184c38f40c78b32046c06355d58e3657527c4c5b31f11567e09e959eadbb0dfcaf64bb5820a2ed22b6c37f0b5204f42b681caadb707ac8f7567b856259eab6cc34f0595031e06381beab8f571cb6456d7a112422c2009084adab1cc439b960aada709cc17c54438c86510ab68c1092c9d5aa62ec96a8ad9f1f4c3fc9128ad9b08f41ab8792ad970d9ca95512985620c2489456c986b61d9aa41c5e529055b1e18482caac27584c59656c5860a3bf278ec4511e395b0e3629222ad83099433396bf8c2e1a32b3dc3592cf65a2ab52c7352d495af618482fcad773a441bd82b10f955ae61ac81052d0a3a429eac3592d164f54b1c56b78e0612dc15d56b58dce09a2b59c4e509ce1c5c1e756b189d2166ab57c309058d57b62d295ecad5b19cc3838766976b04245da56ab801e0f4ab54c5db0d715a9eb538dd8acf7042cb3d56a799aa1a746eb56a58a9251fab51c3650741201609f817c85930b244024de98b4e37a2b50c6390bed5a7e3f78804ab3f0df43fa93ab05f2071c0ff80cd0521) (q (ReplayFast.packedGroup 6 0x534c0ca82e880a74d24206841107e2186c30b85d90bfe0e9c9f1954b00a601e403d806f1bfa381c70f8e271c5e37d4314929d1c56198c14082030a1a38ca101c1df0df60bdc2eb87dd04054d2e1d883470b120cd40f080e30126028c135802b056a07d29a4d3411e514d1e0ef82bd0126058c1d383470b120d0c2c280e101c63a5473080a300be00ac76a80f101fe3b140069477097e40229a0c1e10c224352286c7610ebe190c286533f962a19f456653398ec61d841d8975a8ceb13cc1ec40058cea001440f5337aace136cbb052cf8dc21b1c7cf52b3809655aa956c3f71ce51ece3b186bb0dc21b5470d87b31c4d4a9e2ff84112941475e0278347066a475a952cfa70df63e8a94ec763068e0cf43af863f2b0e0a4435c51d7ab0a389413550d58ec61d841d896a0a19b03d40c3815ca00b5d84ab3410d9ece3d7c7b1810d1ee51436286873ca0030bdc27c827b1949143e287953c913f0d1c19e8293200a3e3c7b38fb120020bcc364827b1952227ca0d81fca13f1cdc28d507fa0fe0ff42048fc6a0ff3f8c1fb8fca9fc33f841fb84011f9d3f867f3840d1f8d3f760c1945c9f9b1d8c3b081e1075e18742fb4f618c0212f422e83ba9c8717fc2fe8fdc892f559c24b95709b6b11743018e430929362e03094e09aef18649d7439b86360e6a6b5c367037900061f9845d0c060f7400083bc9ab31654a9084ea9a9755bc116822123d9350e1bb834f05620e6413f880c9a0f041c6b0950e99ff128434586f285830b0431b865e973b0e2c3b94b3f8b5e0e240eb4891827a50c418495a890f70b74b394859aa5e13d42e985410e1e224442c453d80d600fc29e479b84a63202289cfe1141113c60b684f50a8106c6231803710f6217a0b7c2c10362183c30586110e8e1cfc3a2879b0a2613c459f840f02de5df41119090967f5ddcbb990cc8a271e6c30586110e7e18dc3a2851325564acc958821125bd2c763c288498ef2360a289c1b10c1e182c30887470e7e18dc2898849254a4aac83f48498eca1b64982451383620b0439f83f50a261d9436c93110cb618dc1f5451385820fd430586110e8e1cfc289938b112e4352289c2c107ea06c43c287790f061e6c3058611097a144c95682232619144ebb8860f0cae1cfc3a295130e6a144c09c97851b151e6e3cd82c08fdb50f48f89207042641423dcc39103ad0b060d8865b2ee20a2e3c28d6683db56d435941b1aee2195c32d81b103da1ee46b541ed83620b043a2873f0c22195c305860f2ee20a2c9b787ed03da0c5c1858849163a14bc5ce8b372eda2cfa5cec7450e7e182c30786110cae5dc4145936f05821fb40d881ed061621248038d58963b377c8038b3a909314ac6ae41ed83da14ac6c747ed8e8a1cfc3a386110cae183cbb8865b0c160b040d8828b26de13c47b082eb0bc2177c39a87ed03da14d429c8d93162616ac0c185c70b9615cc2ba851d00de555c07180a31da91fb6185877d1ac913c695392a5045242a217ec5912b590a2ebb887450cae06c417e828b1b01116e3be8dda85170c2c25d8d4b0f0e1df41458d650b2257f217ec6110cae5dc416081b103da0bf4803830b1ab10bf630886572ee20b040d881ed06160c5c58341ed9b12401c589830f1a7906c63cd873f0e8e182c30787450cb6184432b9771269a4d2416087211ad607b46d597810efa36d4bbf8d43269214b458e964d173a0dcc3be8db70b5a12b41aa82eb020212f49a881b12a3e36720d8c1a30cfa116c2318c6b03623f343e182af0fea202427882fc8f371cfc3a3860f266e5e2a0f6c7450c1e0b04096873f0e8e1844175812b200e12ec305865b0cae4d2408082bd0bf21fb499c929d03da0fd4207934105f6427a0f6c03b06aa2e741df88211c3a1e6c6a187c503da0dcc40782a907311fb6160873f0e8e1844175812b200e182c32d865702021d943be93372efe2c745ce8d430282475c9f99501259d0bee03780928583195cbb882c119fe1fb417d86570cb60b0499b8d068fdb0c2c67842fb8cae196c160978d1a0d0b063a2873f0e8e196c30886570c16183cbb8872106b60b046b58311269235dc6d5870d26724a7425f877d1b6e5dfc39a8d4306e60ac416587ed0fea212417d84f504264d04a8997869aef1e1cbb68db485831d1439f87470c22195c305860f2ee25dd499f8d7705821d94bc493492536101c20781eb268e4274630910381c609a2160d34b05821d949524d77af125dec9a49103267235dc20785952ab2427c0718482a67f1cfc3a3860f06225e2c18893378e8a1cfc3a3860b0cb6183c9a486370eca4cdc1fa840f267e0fac84e578d8c1e1d1c39f978ba6721d1439f87470c164d241fa840f2f155dd63a2873f0e8e196c32b860b0c1e5dc431b97752f1a3624386978926920fd4207934107d65e1abc6c7450e7e1d1c32b860b0c1e5dc4bba831126920fd4207978b0eca4cfc84e877d2a261cd495a578b8e7e1d1c32d863726820fac84f5775af163624188934da6724d2e3b29336a6935dd49a55103a6a24d3499c8407081e118c9a4909f01c6440abc5c70d26720c44bc4c3071a79352e6ac83b91a955e1e84984bd213d5e162c784e2af07420c1fa9084a5c707ac18a9288a5674acc10892e2af0314a43bd977ea54f1d9485692a704524ce2bbfcdb70e6a36c2bbec76520e15bce1b396f2aef7) (ReplayFast.packedGroup 6 0x36c41ef843d1c5d002e317864f10e6510400594e083bf18bc39085d507aa0ea4006857f0b0a40247e7851b0bfe18ac30b861b2016403c35e86630df6193c43a8873103e51040ef885d1ed6540c776462b8bfe00343b185890ec215fc2bb875f0b0a07842fb862b201605dc3468e031f26115c01b86c90cab4f4c1de462b8d7a198c45c8a97150e1c8c80f45d58ec61d843af81e10c221754315843b094e126c25280f10caa17dc358869b2016403438490110ed61afc54b47098e7e1d94807469b83c21d843b186110bee00942148577002e5a5489d875f0d62016c6fa8e0f1cb2390431683a9001a330c34d83dd14a222dc412870b0e1139667ec9023097a290433b8a789c1f383c814873f204d383e0f087610ec618442fb875f1c1e1cfc81286bf1c832a5c3bd8a8e9c1f49d48158fdf05c63b3425f86bf14f137d61ea857f0b0a1c84279851b14ad330e3af8a4d14fe19dc7eb900b097e12f476382e3204918ae308847b0c563cc250ecda70d3a3692315c62d001a175402d83dd104a21f431580df1e2a3c2c720821910be3c1479686eb284118ae308847b067a00341a382971e6239dc3158f0a8bab184400685d502ee287421f847b01c23cc473b8f0b1e96390250ec6110baa03c4375849b1c1618440068347067a1d7c23d94211c56381c149827b19861de466045d5910217547134881ab1e017e1a3833500bd175670986032ca6384c00682e30e9637e470f874d0e7e383c71984f327b503c63b180538dd61a32006c0f10baa5a1c1f89567001a014c08694911e3638042018f248bab00340298f1b1c020fe478a447b8c6a5602101c5890aee11f40bb847a821b0cd42bb83430b0a1c6c72c84e681e33ca4029800d1e361014700405f81c609aa006c00d00d2014c078806b00da0d1c19e82911102043483f805f1d1a3d8c7738f8b1fd609e43a2820280bf0034042805301e2220483f806b00da01a400f87630ec2078402f86110bee19442ea489f8e960ba2440c0f1001a014c1f88e491f9a504419e834700d201b4148806b066a1d7c04295cd0d6a17547f18e8d1ec63e2c4408ff08bab0cf41a382910ebe1ad42ea86611dae3b6c7748e751dee2206367827919ad19862bf833d068e0a443af86b503b616143308f971d023d5c7cf86370a4a39fa330c75f0d6a22047b38e7d1eee1b3c33048818afe1d7c35a833d03b622047478e9b11131b3c13d8cd691031d7c35a857f0b0a09e43ed90190c6e149450e47db84f215fc2c28bd715c2335c10b813f0d9e3ec46698ffd0e8e14922eac3fd0bad03c60298347066a038c78d80f107ee3c54724899f04d503c6029800d00d201b403580e31e360cf41a38291003e1d8c3b083350afe16140f085d51de23b6cac7861104d617dc4cf86370c6a3b8c29283f501e21d4477645d59e0a3c6c19e834705221d8c3b0857f0b0a07842ea8e951d0218442fb86370c6a149475090011d35175619e834705220cf42bf81db0ec61d842c281e11e5218442fb86370c6a149473f8f30840717547fb40f1867a15fc0ed80f11dae085c76f40f181e239f410b8e8481e303c47ad8f7f1eee13e417a827d194903c673f82171f7d0036020805307e20d1c19a8093001a0ebc2ef85e703f207ec07880e304d6080c7f0888320123fac1fa8fd284070fc404983350686080c3a58f290fb60fdc78d47db875e3c52078c3f1066a0d0c086907f04061d2c7f5805f9fa60fcc7fe400d87e2010404983470b120cd41a1800d00be03c43ed88892d0d03c62c4834707e20104006805f0042024c02983350686078408694d3032a03c4b03957f03e903c602083f10126014c2c48347001a017c08681950146034cb1980f11e2a0fcc78d40f19f1e3ec410b8f6680bf038c07080a2801b01041f8809302c6014c1a38335067a0d0c2c281e1005603c444087db01c6038444f82bd1daa03fc0c495ef041609acb71899f001a3e4c7da82171ed500366fa8f631cae3a347e38ebb03be017c1d384bf001937d61fa8f5f1f0e085c7d547db87e2010404980530aee161408696871b5e559a086c10d0fb63f9c1f98ffa8fb7101c1fa8fe2821b3f1c7e583fb1f9d014e1f8810d0fb60104037809307620d1c2c481e100a6038c07080a30056227c15a9514913f0d1c19a81f503f6185c1354881a8ee534c07f405380a63c541f8810d0fb64d24020806f01264d041d887630b120d2419a857f0aee0d0c2c281e10c3a5a1c7e6852328224ce4a21863f024a222427383a5113e104c4408f6a911351ec1014881843e086c7c78f83082606547c9410d80a64d040868fd30fbb4d040f0861d2672192e7b782191f2d043602983f1082e192c3268235044204349fe8f5e821b0ec41ea87630b120d242bf857703c2013c724861d2d0e3f34a08956704964ce4a2182bd0c7e115c25d810d1eb63dfc7bb8e7929663dec44086fb111119fe33186bd0cfd1f6e0f080531c26187499c8e0726824a74711429b90c209aa029c3b10ec60d1c2c48761069215fc19e857703c24d2420880532672510c2fb863f0fba01e403a806f1bfa0a6c6fa8e071c661f6c71547dda69210440f0805326720fc420684090fba4d36703929d8436382a3eec1e107624ce41a385890686161402081f90a1a51dca6980ff0056581c05180e10baf3e3c10d8f668a1b3e4c10d8f6a8407))))) (q (q (q (ReplayFast.packedGroup 6 0x18447e58203001a1d8c3b081e10cea1a6c230888b1ca620ac1ee805b0e151e3624986730bf23f4c3088763068e1d8419a81e10c6a17dc00b81f904d6135c7af8f8704321c2e06e8e128d3717e47e98611001a07847c3869b0c4218d431d8fd91ebe198ca51469b8ec61d842fb8a230cba299233acdbb1b3228ec32985f6892717e47e98611000a3f2c00681e11d1219d441384931f0d19d603087630ec21d7c44983dd29563d7c3108fd9289a1956358862f8cba288a249c7630ec21d7c41f888709261a847ec86350bee18163bd8a6a8bf300147e5800d0c4e17e47448d8b105621e47c3800d046208cc3708fab1c260e94721864e8bf3189c0028fcb001a3e1c118823304361b847d58e131ebe01a41d293fb1c863f7c327887328820f6442e84ef09e63b8c7e7818b0409175600286f689e31d8c3b081e102ee185c73085f70ca61a3220ec5ff0c0a40720efc0051e3d000643a887310325104000400988ba117c76381771c75001600285270baa0f5400687610012111c0ef8fd31c46016c278861b05c6549c762871f083a05cc25f82dd033a1e547dc9021043a54047b744f18baa077c7e980091c460014006901d097a39ec40b881d2882501c44e84f120423bc4a80864a83bf00240ef8e1304663e1a0efc5d5000a149c004876128f2077c30d82e309db0b74a93871e83bf175400280090a4e0f54223862728f217fc00687610aee161427181df0c2e57442768e2f1c1637e425e821b1ce628a470388191d6e21d4a738e2a89db1d7c1198fa3097a30fc3bc8dac83bf00240ef8e2f04663e8a0efc7650017389c1198f9a8013175400582e3074a3ca40ef80091d6a08c475841df8baa002c1d28654801300342ea800500160e947948627102a205ca20800903be21bc7ad821b1f05077e33a8fc2801300342ea80050082002caa782bd1e5212fc11880091f4e08c410f886f1ead00260ba84f300121e52005c5d51e520d1c19e81df00160f7e7bd821b1f45077e7218627000a149c2c2857709c60f54006857f03be04ec27a883b0a3a20a4415940710f2193c36f875f1f0e12f42768de083bf077c1ef843d9e0a087c78743df87be3b5c10d8eda87bf01040068347067a1d7c03581890126129c07080e305221ad41ef8e471cfa3d5c7a58f7687bf086c78543bf89e63dfa0efc0050a4e21bc2ea8752801701b4070820b1dc9001600281df00163c3a1ddc75f0775002e1188f0a800b00140058f3487772ce43bd8b3480171d2400285d5201240443138743201e3f3c80485ff001a002c7608e73103221d432786df1f25002eae886170eca402a002c00b094e00120c6c013001e0572002c70b001617e478a874f0d7618bc2ea800d0f1a10f40c683df0bfe001425d92b3077638bc34d887328820efa34dc6bb001a193a1dfc62f1ca10eee2ff86bb0c5e130c3278873288239446fc400587be17fc2ea86bb0f1a063421e874f0c5e0ea400685770b0a0014ae884eb077638bc6fc93d31ce50eeea508a971faa205a002c00d0bb2185ca8180050d3638ba002c5ff0df6193c43a8819254e0efc1dd80051c4d0f7e2ea86bb0f1a063421e874f0c5e00342bb8585203a388c45c881728820f7c2778a9709d6574430b876520292a5e2548568917318140068e7329423b1425d92b28f1b3ca4006862f0bfe193c439944110ba3b422fcc00b0d761754804870b0bf21e3470f48b790ea26823c6c2331f251c2e3858f248e4706c4730470b83be1c2c00586bb0c5e175400685ff0f1a1aec317800d046a193c439944110ba1c8c700478d8c9e21cca20947910ba10f476f4723887a3b42385c5d50cab3f4c7d582311f0d17e60208fcf0bfe18bc00685770b0a0e94271900f0c9e21d4439881928824ab442e8ec11dda0b6c7ee400b83be002c317800d0ec617e48068fd90bfe1c2c81181770c2e1a347348f9f08ae00dc36f86548e1717fc317800d0da2193c439944110ba3bdc21e8e2b04663e7a384ce971fae01842ff95308bf318bc00687630ebe1ad435886410bf221cc3848f5f0bfe193c36f8f568e130d1c19e821b0442382c34fc0e1052117e6006944110ba17e410d82211c163e4c21e8eda8bf33dac76b843d1c0e08cc7ab443d808210f4a3b400b83be1b141ea85d5001617640ef85f90e4200342bb875f0b0a1a7c3aa95d109d61dac6db8de50ace15845a18ded0f0e365c18d8d2f256a0424765469f87aa17540ef85f90e9e003419a833d0ebe1dac6db85611bda1e1c1cf8d968bf31c84006875f0ed61b146db84470ea610a61d2875a83bf17547944187872e365a005c5d5001a1d8c3b0875f03c2077c00585f7030e1d3c3b58a35087a51e20c3c1e10ec21d8c2fb801703f610a42ea833506863ca42fc82e9030e51e22fcc75f057a0b6c2fc800d0d923ac47c38f9d1f4517e63b58a96830f10f40c880928017175430b800b1e5a1af4794400b8baa077c30d86170bbe17e4317800d066a15dc0f0800b202a3f5c812864f10ea21cc40c9441255a2174a558ec71de63a5c025818701ea01c401580991cca00dc1df84bb038650e2005c1df001a002c3af85530ed636da005c61b0bf2077c2ea800d001618ae3b2901c8017198c31783a90ebe193c4399441110a2174a55800b0f1a1bec77d8e9d00e218ac3918db70d3e10f41388e2f27f21a6e1108f7a8c57) (ReplayFast.packedGroup 6 0x191c03d93fd27d6154c225405d800a00dc9a084ed0c95002610c8f6e800b002c2438203000a00343b1876103c2017430893411f8e017c0048fed08ba19d2004c00526823f1c308800b090e080c00687630ec21d7c0f0817709e20ef472b8ff108be00242fb86370ca626247fb405f800a01749a08f8b0016121c10186bb0db613c47f6405d806e0174078805e83bf086c70340f183be3cb41d887630ec2078430b93390bee18fc07841df83c2077c7eb8617267218bc7c341df801a188c00586c70bfe193c43a88191142078479681770c2e4ce424a405f80ba0ec40058487040600343b183470ec20cf42bb858503c240547e98e2302ee185c73093390bee3e5c22f8f6f0c7e4064149827b197210ac1f08091042e40246648adf1f7214b40ef84e3198d017602e805f1e523c5444b800b08ba1b4c02086730762121c101800d0ec61d842bb858503c203c431f85f70c36174c7bd85f91ed6138c25e86f71b7d17e67bd806f0aee161421594d31d5a13aca9445d380de18a410d821f1f463e0c0ee94df1f25173e0ca809283bb07747b040f19eee086c7cf405f8ba6388a02ec05f1c16002c02f8e1308ba1b0434c8673090e080c1a3833d00ba1bc466688970525017e00586c10d3219cc2438203001a017c2fd85f90de218ac22e81b11b3a10ac31680dd0b9e397430d80f11cd918b634c8347067a0a5c9f38ccd04fa18b2315c6c10d320d1c19e862b01ba0a5c9f3862f84363d7a315c673068e0cd41358e5308c2095463b40f181e23d820eec81903b917e600586c10d3219cc24382031f0e1bc422e8dba8b9f01040fc824b0bf6002c00685cf1ca611842eac9a110ee19fa2e7c04103f2092c31185fb0016003422e867f10fa077643a947c80bf002c36086731fa611747cb8fd30d32002c2438203001a15dc2c286f11b3a10ac804805f0c36407427184bd1b7d017e006800b090e080c6ce8699067a078499c8eaf1ede4f3413d8ccc801700140068f1f001619cc02f81dd0baa3fac7e98e230c063c2c07187230b9d17569a088811c2d077678f800b000a17540ee80051f5e00141178f8a8bab4d0402f8f288ba7382c44b83d48b9f109ca788f3083bb077c0ee44ed8466525202fc05f1e15077e3b0861b05c6077a0eec7651fe503c640c88b680bf3c7c0058673006e03c4020806f084e038402f934b2e9e07e2078c0370466086c44b8e0680bb09c413d93e71c0d00de0028f1a80170014006800b1f8e3fb430b8f8b01e23fac2768e17008207ec15e80371fe21b241188faf074a0b6c7f9805d1d7500de2768e1728ae092c0bb8e57006e03c47f58f8b001a1b9c278845703ba206c3d78b5f1d1a135c10d8f6289db03c47f5849384663e2a078cf8b0c2e03c437584931c2e08647b1849b2841124e7c5800d068e0cf421f898508f63d8c7f8829304f61b34660400b83c20ec49a0800b1fa6405430b93391f2e3dbc10c8e23008201bc213934703f5002e0f084932672185c9fe84270015124e78583d584363c120efc74f09d901762ff8e730f2e20642e9805c800b00140ef400788c628ea002c00d0ec61d843af81e1000e001430886350caa17da1dec7631bed001624983bd08ba117c002901502ee3982002c00709260ef422f87630ec21d7c2e7800502ee185c72584951c6e51343028d9e800b001c24983bd08be173c313845d000a1aec0068708800b001410184f1202a173c20e43bd800e001410183d5001a0ef427885d5202a10747cb84d70db63dbc6ce8217088a3ee41d2862a8bab00141de82030dba36ea20ec763068e0cf43af86b10d6a190414843bd800e124c00686bb077a17540bb8e61083a38dc2e7c4d7092a173c7ab823301ba381a2e7c2210436037470544959c96086c723441d8bfe189ca408d8a877b001437b84930d76173c01b8007001a185c2fc8f97077a3a5426b8f6e877b124c0028203001a15dc3af85850432085c7118fb9074a574420e901d09d63b141de84c31036370441f877b0929173e03085ce8c5b3a54740821b1cf917e631391148013197450d40079e62001424982030c5e001c31684f1202a1b1c6dd80050406124c1ea862f000e003431684f1202a1b1c6d2844508be399400485d9068e0cf42fc806d0c650026249845f000a080c2788e650aee16147cd82311f76574443d84eb001240942618dcc89e31d8cb5f4007800a080c24983d50c5e00343b187610aee16140f086bb0d3605dc30b86950496001c278960b144628ec222845f1c9608c472795d1074a13ac0048e6d09862942278c49302ee001410187630c2e1a541258007001a179c278845f1c9608c4119821b1c9e37c472395d1074a010432280091cda07ec73882bd1f3913c62498177000a080c3b186170d2a092c00385ff001a366427883bd10321c2a003c0071cc113c630b8177007200dc71d84f11c9657441188e4e8e17003441e84908d37001410184930dda18be00687630ec20784308862f0bee288c51d845d0cba1d8c3468a650d9e3e6a317c6110ec618ec328868d0c5a17e61a3833d052617e2316c45d0d8236ea2fccf7311123e6a249c005040600343b187610ebe07842fc8fd30c22124c7eb868d0dca3f6431785f70c6e194c7ef876b1b4d124e2fc8fd3000a3f2c3b1875f09261aec3608fc91fb1124e3c68fd90c5a001424985f91fa6)) (q (ReplayFast.packedGroup 6 0x17627a84f3234d00de01b9157097a459201bc4c1097e4922006d263244208c4919400ba822030c72440098b1e1712002c0091e3e00340029687001611cc38d9570801b0014b43800b1c920d1c19a871b2ae211d4135400b80163c9400296871c92092c00580370c3a57442bb858509ce125cab38433086255c422b84731e520ebc0068e010ec61d8402e90250bf608847bd944d0baa409a02ec31d1d4e13040b983ba806f001401b843100161d7201bc005066a392404683470c3a0a6a005c0052d0e0cd41a1800b006e10bc99b403780ba002401b8ffc80bb002c0029687066a0d0c21a9491200900de004805d006e400a02ec00b00123ec4002947b046a386a01bc64900160014b43861d066a0d0c38382e909b6511ca3c400b8016002478f400b800a002c3b183af0ec21874a26968705ba013c712803720461d948134037800a10bca088457009e389401b8fcd001619143108e490496003402e92750da217ec33f88770c9d01760068005085e504401b875f0d8a1dac2508db6806f00147e6800b0c763ca2005c009000a39248eb800b0ea23ff2005c009000a39248eb85d680130014b438e49009e0cd41a184870012002c01b843728f6136ca0882e9032a024c03480c301d500de00280370016017432496870e361d7201bc00b0012001430e85770b0a0e9401b400b8afe001430e80090a46511c2c28fcd0016191428d8e492ace017432495710ec60ebc3b0944d1f424b3c6e980671fe240a4279900c80cf0174002861d001255c40058763075e1d84a2692cf08ae003477282710ba1002e00295710c3a0024a23956700ba1924724800b259e3e840338f571f26087c7c18dcd074a57447d184c11d61019e0028e492ace0174324957100163e84967861d0012511c10d810d1ed60e94ae88f7b04063ab2005c0050c3a0024a23805d0a1a001430e8009288e3f3431e805d0c92002c08c807b05c657443ac400b8afe001430e80090a46511c2c28fcd0c7a146cab8805d00161884b4382bd1c92003403383a508790466002861d0012511c02e8649098210a41ef410d843608c47ad407b9d62086c756406780ce40947d1868b00f5019e2fe810d0dc201ec327868b10e63fb47b992752882019ca47410d9f163d5c7d380670df6523ca2a870e80f71b846ef821b077e3d8a02ec009000a017421c8f2880bb00249a480051f9a5a1c724804f2822559c02e8487068e0cd403d81250a7a024c034806d2b9a198476b8edf042e3b6a03dc3350686017e38d82e880bb121c0029567282200249a496870c3a39240278347066a15fc19e8585074a5744a6e872d032a024c034806d2b9a0a440ed841d021a3dbc7cb8ef11d2a1f6c80c4009800a002402e805f0fba00147e68feb0c763e2c10c8f6280bf01740048493000a5a1c02e81e10c3a4ce4324805e801301742438763000a0ebc3b0861d001251347e686450c761d7c37a807b0466406481086cf010d01ee24386f50ebe3e5c7cf8fa7259e021a02ec4870016389c0bb80ee801300147e6861d00ba002470587b30d9e388c31a8e2a8013017403d86e10d9e0ef400280091f9901ee02e80051f9a5a1c03d805f1f2d01ee31a86cb1f3d017600580051f9a003402e807b03be3e6c7cb8f5702ee18d47258f9f0f4651844499561104e3ac441f817309223e4c22b811883bf00340028fcd00ba01ec0ef80098c6a00220efc05b001600147e68621001a08647b78f731eee05dc1178e4707ba3d6c3d188272ac220fc7568f7902e6115c7b58119886a504203dc347067a382c7038e230c6a0a4c715827b1976194c66b405d8c920014b43805f2699002e005807b00ba388c70581df00f6002c02e8e230da6001433984871f9a18741d787630ec21d7ca2686450de238ac71980878ed6376a02ec00500ba39243398347066a09ac03d848701ba1bdc20e405d800a39243398347066a09ac03d848700ba1bc4002800d1b4a10dcb438e49075e15dc2c281e1018602c404381192ae1080e2608dcc80f700147248673068e0cd4135800b1f9a18840068649268218d431d82d500f6030c71f407b9c2e382c7158e070cc609eca528892801719cc005807b090e00147e68203268218fc3784203800a3f3432880051c920d1c19a826b00fe121c22480c3282101ee005807f0ce6121c0028fcd00f61f7416a84950892080a24ac57f0b0a18dc31d851b092a08647c98f8b1f4e13cc6e944958afe161428d8f631ed60efc6e943bd9f3e08647bb42d58db61b047cb86351f3d01ee005807f0ce6121c324807b0407001430e85890aee1614a089567090251e443d80f1aba2537203dc649001601fc24380052d0e18740f084492672017a01bd5d109cd002e03d80051f9a5a1c0058435006e190402f407b800a3f3401b8641001610d4325405f80fe0d1c1a4833d28f208cc16a405d8da61b0480c4037800a002c20f8487086a01fc3398fcd0c4239240068347066a09ac37880370db608cc10c8f6f0c8a51e443d8feb203a406481083a900b6180433186fb07ba297caf94037800a002c21a84870ce61bc47248347066a09ac20f807f1f9a1884b43800d06920cf47c58f9f1f2e0ea402d86630d8217ec1ee8a5f28f20b54412887b0c8a4a9440f400b8ce6121c0028e490b1215dca0880c3090100160058487000a01fc01b934100ba) (q (ReplayFast.packedGroup 6 0xed422184950f0e284224ac78913f50ed61c583bd07460e2c20e8029003e0a640ac93e5002e04bc2f38303283e12545ce8571076a162446288f511a623bc4669711117d162644587dd0b12277c4a689db135e14c409f83591a0d1f7648489371232244c498853111110ed61d783b50fba13922c4c5891382041415896b9228e083c8a24495802e177c0fd85e7003e507c3a3943e883b107424a466386da20a2247c38b2c69107622186630ace107440a848f144520562218a648cc717b42f393a10cc650d220ec41d14ae149c44585bd10ce4eac4ae8ebd13a91efe20290a28f731d146f747b5aa1e041c3df441d8aaa10723c6d6eb0f71110e3c38442852f0e3c14b4655894e0244076446182161e32221c9fb0886129c230865507164f943da800707461f760148017075e0ed418d874f0e9204bc45b47b5888611841c593e50532129c32a87b51456237c3ee89230b3e14c418d8883137119562af80072ba627b2230c6550886129c2db84610fba001c40a8568911b0e4414c47dd894e0e8c4f644618886129c2db85e70bbe00a400f80170fba001c20e89ed11be5da41c5846106364f940ae813703f6507cb9897168fbb1d242b48def0fb9110e4fd838b0532574c44687b50bce177c00f8017113a0c6ca0f81fb08861d4479f4443802e177c0fd85e7003e507c22180932ed25cc4989489d874627ea446c9fb2ba627ec2f889fb00520e2c9f285df002e0ebc1da812f03f62274450962d06ca22343a58745116f13ac2b88b9c911b0ebc44684e891430ebc3a6875109d122762f3889b803e224ea0f943e911b17b42ef83af076a13949f685710d2a1dcc39f86f69117168c4ae488982122242441c5bd27c23a4243bc3af076a1654275483f87025c6a3dac83f10ee27ec3da892b0f6a27541c582bd0052007c00b82992ba6295c097815d11d20504082914091031d1c37b487790ee27ea43dc1411a0d21de2f889c0907f20fc51d4875861e07ac439c2b12d7120fe4fd838b0912288c24385ed0bbe5a8c34a869a88870ec41d784a7088520f638d855f1d7120a605f93c2903f04bc27544c9ad1657ac264481b8a7202040c048178772455a40ac29907221f761d88029003e0ed42d8873502ae14923edc70d22c91ed61d983af0b3212843d9c0c108f91ebeb89813503791e8e38692008f2f08049084795827a45023c6c03722b91cb6152887e8e47197404942c7ad3e0b1a14bc6ab052d017e1ce833700bd1c3e1c8965a8e171664b1e470987f2416a369d293250e086483846c786320e8a360c3892c411a6e32e86f68cff290408388e28ceb0c0c3aa4495892a19522f8c363063658b224ac675092e17b42f385df0be21e1c3c28495151d19d624b80070f0e28b2331c0d90d6519862c085c68cab574c4fd464b834e164c16a46338efa28d2317c62f148e19f44cb462f8cee19e44c344978b96129424b462d844e083c96e462b8b56147224bca23000f001c24b83f12ba611822fdc3892af1001e00389fa8bab0e1ca2544f38bce13ca25fc097111a1ed40674007800e0ec41d785d50bf612fc31083f5245e18a61cb921c8c4348b41cb921a8bf718842fd44bf87e2125c00f94ad002e551400385e70bbe0ec41d7865f0e9a1d1c25484e90a4212fa310c40d07ea0ec492845fb87620ebc9218401247917e62d785d78b26171a2eac0070baa0ec41fa8407249917561d883af000e48fc1fd923c8ba727cc1dc8a00800f17542ef80170ba607ec00f849707e2024c2f385d7063a197c91085f90bf6038c44184a12a86001c300c2172465001e87a800725bd17ee1f88017003e125c04985d32442177c0fd85e7063a17e41f99343283e085c96c45f98bce007c1d79333283e085c96945d7875e49042ea83f724c517561d8924e8ba70ec492783af0ba6175498d83f725f917562e983af0bf2175c1f885df0bce197c24b83af01c6220c250826921f24bf42ea931c8bf30fc42ef85e70ba6125c2fc80e311065c622fcc3af0baf4c4c1f992fc8ba70fc42f385df0ba6175c44185f88baf0ebc93183f72481174e1d785d30bae498a2e9c5d307e2177c23d85f9803e179c1d883af0bf20fcc44d820f283e4b4a2fcc5e7003e47dc107941f25b1174e24b85d30de6038c13485f9256243bc12a898c8bf326341298251220d175623189868ba70ebc2eb849707e2179c2ef865f0ba6440c2ea45d787ee089c95045d5a55e4e649cd82530d86265a2e9c5d326be0fdc9c645d387fa0fcc9b445d1a5fa0fe49844589827a05044b24523a6aa100c20c840f26ad14361fa8401214d13ce2ef865e89e31e0c53244bf94de2a042958a74883b16c420e4497892e12fc20183f5075e414a276c40d216912fe24b84bf07620ebc207923c897f0ec482a449787620ebc920924f07f2416224ac3b1075e19742b38091088d110e32e8442892704fc8a04491871a4ec223ac5912cbd118600f8017012510f61d883af086a48f41fe9242886b0fcc2049250885f1044a5d439b86c60e6a214c4a50b9510761d883b518610f7e3e38845098d0efe1c883bd86c60e821ddc46124890b7651d848d14c90b563af85ad27750a6e83b97628407199c334829683bf01b4a5641dba3f24884112905882330d9cad3410d8b5e171a046d58b2ea101ee1b38e2880cf46742dd919a80bb01748cc84f724ad) (ReplayFast.packedGroup 6 0x9ba2fbc00728a517d600385f68057001c01545eda80a178c22a4421a81a003c21045e78b621cd43b745df87fa208c6c540f1874a03c22e9c06f29ed074603b81d127ed16262078403247913c602183cc89c700fc03580f502ba226409a4497ad9a203a24ac227041e3dba21ec0051eae3cec1098e0a886b3754669869d1ba50ed650e8cba876712bc2a284e2875f013c72495492a6d0cee31b816f0cbd02f694f91f68167001c05980bc85bb001c05c93fe83fb4654828816522a900a6009946c802f5d0c00b905b0432483a00bc23304364132003c0171172001a012c0d9071a4fba00fc5b30921001e0038017876a2972003c025000e50d40fe84f0800f125c00385590a9e0b74014801f02b20cec46c8a071402254c09f8017086a125448f401785ba0cec46c8497000e153c5038953027e00a400f81590ab20fc42f685df002e0ebc2c995e710da25fc06089f30ba61a5433e91e08677125c0fe8007004a17d42f685e70bbe0ecc3af85ad0eea1dbc19d8ef50e8a170421e449785ba0094014801f076a297424b85610a9e156429389ed11be28ac51484ad0b12255c0ac8377027e13fc8d187210ed628d4302c5ad0edd162616e84970ac227b401294350c650ed61da860489e30b744fd4443819a110a16ec2dd09e113ce1c393cc8887484c88c42dd804a153400f85e705ba4fe42c48a5d0886177c00b83a3063607ec3d984f3287d18be05f82648a9b129c79142dd85ba00942f383871f190b7616e84f1094217b42ef8695094e1532312c62525224a6c117906e8c4b189484e822525e118969738223211913c62c484f114b915362c48a5d088600943d983a30dde13ce3a880068287050c2798223044e083c96644f390520844960448387161dc21d8c1950312148216ec3b114ca192c16e43b18b121e0c52e42dd94460b742f385df09050b7616e858914ba00942ef8029003e005c2218a23000e0ec4ae986f50cfe1d2c3a881f901265d2c040812f10ee2944495903713810ec62a682dd8b12297416e88a105ba00942f385df076213cc379865e89e717b42ef8694876317b42ef869509e60b7401283b1075e4dec9cb936327220fdc3128a37262d13ce27982dd004a19cc376843d0c5d13ce33980250de60b74279462f9302286c33d8a2e85bb17b42ef864b0d220b7431741b18c0606c216ec58914ba0b74325c65d0c4b009437a4589892e179c2ef801f002e0e8c18d875103f6224a2abc3fd082e4282241c65f087911d6061847c886b125c01480170aca156409842d5a3ee41e496440258bda179c2c48a5d004a192c3c489fb0b122974012864b03fb1df453540258b12297424b856503fa120c012858914ba127423a85570b2219cc02b82d5086a0ebc1d9859108fa029424b8e830f864eac3128a17120625c4baf854f1515189624b877d12a623641c28dfb0a9e281a2abc1fd090600942c48a5d093a11d42c8867300ae0b5448f877d127d07f624180250b12297424e84750d16005c2ef85910bce17b4339805705aa1ae4ad3836303fa1b9444d4025804a120c2c484a914b9117619a83a0804b00942f685e708ba5784b7486b888bb00942f685df0d2a120c2c48a5d092e1bdc3a883a2804b00944fd44358b1229742f685e72b6a1ae2012c025116e162452e88bf092e0ebc2ac94f50efa293449f8a7f146a155c48140258b12297424b8565116e009444584830b12297446284a91476007c014858914ba125c2a7815d086a238c3a78624886b007c2f384830d56162452e93f9092e117421a88e90dca098ca1f48e9a44a0e5c91b443587621d4421a8a228c4b007c2f384830d56162452e93f90ed2125c35d83af11c6465c90492490e921d449259243087a1892471c3af0c4122de2c488b691a749fc944821920d120a695b821525dd0096241858914ba16b435584a9092e00a400f8017004a032c075882901b5233606d80ec918b120c2c48a5d0952005c012888b0196487c1cb9231118a4974372826324b6089c8fb48c58b12297424b84830ce61d4437b488b8906162452e86ab0952125c2d6801f004a03ac44580da917f162452e88b98aca125a45bca5d0ac2125a2c4c77b0b11174e2e989ec914328ec2448a22913b08048c848179dfa5d7a40ad5a70d711ece3bd8a348f13046435c467f8ef6240a248c0d909211626241844314d5117e22f845d21cd120ea7c84830b1115361d983af0f65120e241848729f2192c33f854d125519fe40a84748a9b1e242b0878929f2120c44e854d0aca192c1d883af1446122c2ac867f29ea455c1f991588a9b291c2a68a2f0ab2159447e864b075e29e4a7a8557820e205a2a6c96d0c9600a400f85630aae1534a7a88fd14f20564543810709252276a7c85ad0f12222e014801f10530e4444581d6902b17b42ef86730d1a164402b82d48907227440a94f90f12005c1d983af004a20a432584830196127c895489d902a17b42ef868e890717b42ef868f0ebe16b424185910b8218be317925c890717b42ef868f07660ebc9dd84830c5e3caa445c5652dd520a62c494f8902b2994a7c96e90f0a27ea3eed23f21c249723c4c5ed0bce1e2435847b38b321eca3c4c4970b130ed452e441d81b24e821dac3b507220a641da83910b6a1074014801f1ee910f621e83b1075e48fc92683f724b512560839140876b)))) (q (q (ReplayFast.packedGroup 6 0x43f24a2c8db07461d9449cc1e303c2287436947dba2a6094c8a746d38fb61b4a487c0d9052123aea92928091c3420410992b691b707840f1943f0bde178400a801d11b623849129205131a1a3c109831f0cba024c82748e18bde17840f18015003a083c1118225209a481c908831f0e461a3a46dc1e103c650fc2f785e1002a00748f691fd23de0864347904b0cba574c04947a383c6078490a9229041e4802017c1e503ce0d94b9f802f06951a3634687a2917712b426447a383c607843f6468d8d1a1d340f181e1140d1a3634681e303c21fb40f081e3140e1d443d19201098247e23d1c1e30f461f6e90a821320c11e8e0f181e10982281c3a8920d04264162346c1e303c245448a78213205d130e17a89c90bd217840f18015003a009c0f088f10126130c2c9910d026a1564af4865f140d130e478868d1392178400a80270be6078409787db0e3e130c46588c70f4623aa3edc8f10bc200542c785592b62172c2bd849f079e1392261c027002a04bc2f085f30e3e1f6c2f08015003a0fc4040809307a2130a346c2f506ca27242f785e103c600540f2801d03c20e8cb9f826501861a34a3295e901261e563a88a0685eb27dc4e485ef0bc2005401385f303c20bd42c989bd11b61c7c09a93a506da1c2c34a87951176238433e88c70212263a470c8e1021228f245dd1fd058a49ca3cad16122ca1c344d7867d131d0bd64e485e1002a009c2f9812f11b61c7c45d8795121e270c08382f50f1a25123cac795021224b6082892c8f2b007401391650e1a27cc3c6815713ae1e544af48db8ab257a449c44c383c2414c817946b20c2130c4e147db802a009c09a85e10be61c7c46d89b5144a04243ed48bb939222ec47549058bde17a4482478d803a009c2d7878c920b1dcc482876e94371e0450d4a1d8e9a281a50dca0d0ef2284a50bc5912a2d281e6a5956f241e084c8fd49c99392281c18f89f6940f58ec2f485e103c6078450380910cbe050a503d63b0bd217840f181e120ca197c252961093931594b1d89398f0a1e0449c89c90b5a2794ad882b1060a4f5453b49398f0a1e04491893894031c94b4049a19342170a4f9c77d14f526862f4801d0946501249dc725131121ee296887a92670ac49ea4905871e1aca47ec58f0ab2170a17ac8bb0bc217cc25d871f004e005409785e9003a27cc487891b120a0ddc38682f50efa1e14499893b1272153c39a88fd02ae26824f9c9bd0e1a17842f984bb0e3e00740138157229a27cc09e8985129d27ce4e783130642460245dc8cb117623543868985119d24c60838109121d24562d3813f126115b618a856c921b0174927926909f24672464c3070622273a3c0ca670f022982139c91513da09cc48689b111924f143af89449193232413989ed121a26c41c889458efa272a464c9ed04e6232c4f98027003a2322486c9ed04e6232c4f98027122a079400e81e71e1e0d2c1c488c982ae28044a2427393e609cc464890d12360e7c00e80270712055c4828a01827a4652486c8c904e627cc013891503c6079400e81e714020d2c3be893b07220e3c4864a018ebe1df449d490d82ae2414486813d040246e2478c561085123261398105004e00544f6812f13e64552139c9150746235413993c50ebe1df447f4273874623541b988bb06b2068c15889f3004e00544f6812f03c6007450088ff07220e3c0ab88c11192281c4758a1111e2051475e8d430fa21e4c13991b8942316c4b524a0783c6042cb88916f229223c417b8735230528061d1877d11a927ee2a795e893e70c1c4f6830f119524560d389ed004e00740d48157002a069c09789f3119e24544d58315020a3aca4f9c1a913e6232c4a2830f027a3b724f9c1e303c20c1c7ac8f3d041e3e024f6c015004e079c0f082e705ca1c6c09849dfa46616ec91849db8cf227224d0d4050a4126364c689a093ab168c2d48dd8938319e447c49bb937247f412892249373095c12a91ee935f26ec3868a3c8f4707ac3d149a183c607844cbd1f1240e083c90c498d83c60784b90920493130ac4b5e4987860a5b924c2c3052cf5260628690a092ff358470e4971907a504480349578032003c4ab496d8b5e238a4b2c38d01b2074a357c7330d5e5c324aec5651245255e2d7888b01aa0752003c0d1000d254e1b385932b22254c9d247b3a76252743d9473b896e054c28f47398e761ce42fa4953967e247c72d42f5ac9e0bd46fd494d8b5a2e7249fc5b10edd24de2d792a9000e075a498c377125756a40e549238b2657f2264c10b0991193e09f94c885eb21143e942f185ea0bc496342f3a3a60bcc8db4089811e022401545ff8c4e17fc1fb864e815b0954056491f813201140034919a762244e19681c2921301d41f449038cce18fc2fa46fd8dfa137438f48fd8ac219743a948f5895a167c27e48ef8b5653ea471c591093e1722451d5b10ab2228a3e7c5a30f9e16f2003c007276501ee003807a91bf001c7c448d9800e5cba462c0071fc922fe0038f0c9173001c7a248b7800e5c7a450c0071eb9226e0038f949127001cb3c488b800e3f0243bc0072da91ab600386ac90db001c79c4829800e3da2411c00718e11ece0038e288f13001c65a46a5800e582a348c0070d49055600381548247001c091467f800e599a33dc00727e1192e00396068c67001c74f426f800e) (ReplayFast.packedGroup 6 0x29021d7c03524de0ebc1139202875f033401a926f00e6418c218806d112e507c92b864100c249e4364827d075e0fc4a708f4b104e43ac44381770d4249d21d7d411001603ac4cf84a1075e335a218c03524de02b610d921680e700d4119926e806b48ac01a9257133a418c44a8a4c806b48ac039912322ce21ac9309563086243ac01a80ad1c7e50448318225240502b6ab190eb012e10c4307845708e649d405687ab110a11ec350927894af53fc02e486b80e6121c4359543090e03b2435d22b242e083c90180ed01d610e4005407390d601a40399063242e0864915486b90d649a49159493242e1d44528c2172475173e2e7923a947b1d9493a486ba45621ac9018a3d20c6524c526c219242d28f6293804f0872024c5129567063a1c6c3ab486ba45621ac9308225147921ae523886b242d292626b927890d748ac4358439149121ae4359269245618ec0f4860f044a418c4ce80dd1c7e197c92b90eb12d20fec1288c6490d748ac4358a49844a418a2ffc5ff2475291e107922a9483089c9374a3d81c2418a51dc40f0bff1d449344001800217fa51bc00f07d128d604d8471284d244e0ea81d30ae2244a518c85d291239ca517c04129c928b6b43847e94571c6caad89709397383497048f59396130a477c52911e91b061b186c08a1b100c286442f881210ba3ddc54511dd1cee2d9873a8767163c1d9444188821eea0e7c5a9039d1dce19c8772945301d47c24a258c225a42342c6851d85288e21394f0850f0dec1434a1da93a3d524f9c5951c31279e941975293cb0c24b3f49db8db24ca24ebc3612c710b4600282d09383157c6d745198b6a14624ddce5f2e6526e618e95d490530df48944773868e20a239cc5b10e721dca4d5c38b0531001ea4580072741269625984e49333401c724883c92f307b44d2496981863fd2498c1e503ce1d7c1c5834a920b0d94ae9831b13d923fe0f281e11d063a4405293bf136118be1b6862e8f4f17bc2f081e503c209943d3973e8887110c88c912104f6445a346c015004e1a3247cc1e303c2234c107822520e900be01782f291cb0ddcb628ebc8d1b04dc34648c9860a0ac4b6c437383c607941b9481b870e00ba359c8c913620c2c4d5469f83c6078487690f3042243da330c6e70529128e082897e86e70e3c49842f5820a0c549f942d983ce07841b482e483db07b42a7839505ea0b6434f89ed06d20cb40f6829906e61df44cc437386e60e5417a82d90d3e27b41b4832d03da16ac493801500461df43c282991526385452480cb2a8e19f4055831722010dce34f88e485b31a7c0f686610e420b643be88d911fd0b661ca82f50cc21c84181869f03da249c1a9877d0f0a23641b98a930e0e1c6c16c874d14f625e44dc87c70f9a1f04458881b0ece28c433984a30ded1986330869f03da249c1ca82f50efa23641b9871b05be1d3435948d98b560074013888d02ae147c290857313422412359c1e303c229ec47f8107231645cc10a916a8cc31a7c0f68927072a0bd439a874306e70c0c2d58015004e1df43c089e71c2a0dcc2e18a49026238d433089988b8717bc2f485e10be6163c1d985c30946236234fc1ed0aa257a42d587810e6a2412330c1e703c2532a0f6c9bb0b5a249c0f689c113ae1dcc39086612b62250434f878512d22a0c3278a768d3f1e1447c4661937616b449381ed1382275c3ba839505ea272c013801d02c20c742f785e903c607942e5819f0d3e1aca2bcc5790cc1275e1ca82f5065a275c18e81e103ce0b940808e1d0f861e149d589e512d23af454149d7865a0e5417a85ad002a009c0f381e113da275c3a182ed2b6204c24ebc5ad1209272e2d6856513965c2c4e449cb802a009c0f08565139527064dd839513820bd24e5c55902621e324e4c9ed002a009c0f381e10ab21d3c59949c1ac7616b400a802703ce0784ad895e902621e343b9832d137b0bb43a782e48f1b1d243a082ea83db26ec0f6963b0f1907b64dd85e9286a17bc0f649bb8efa299a4dcc1e703c2040408382ed0e3629ea4dac5af03ad26be25494d0935316b4b2049959376439c4dc90d904a6436a4c8c5a32861263e14f8398863306a418c497991fe546453d4945827613f24a0c37706e62522498c6ab0525170e2d585450b8524b6140827d2579243e0f181e5071a243a401c7491bdd1f6e8a591e9058a46ba18cc75f07224f12179d5bd06310bc63ed82f105e6471a178c2f705e24ada3edd2f705e2474a18cc3190716130c3ed89990ef626423edc92d06320e1c1c587db1006272a3edc4c306320e1c3ed877b13491f6e49684c30fb61dec4e2492d89860c641c588db93ce1dec4f0480393521f6e0f181e1053a08040f5927c8f1f0a74401449584020be222ec2b1047a54e218cc45d06310f560f181e107aa3e5c79d82151ead0f560f181e107aa12547a4431983c6078446d894507460c643c7836306ce574c3ed874d287d1f6e0f181e1287e007400a8093135e07843a8865d08721f6c4e089db09d224c449648c7802a007425380928f1f0c6446d81e503ce0d2c0f08eff04a63c2218cc3a303ca007401381e7131e0c641b188c712f20d2c0d4894102ae1e3a4c7c945132a263a4d7c015004e063c097499583c6005400e81e12ba6024c32e943e931f265426187831321095e4c7825704aa4a4a4c7d0f104a6)) (q (ReplayFast.packedGroup 6 0x16ac0b040f3802a008c06580f10d3d018e0f081e300c650fa04ac1e303c250fa031c1e303c2018c3a8874b0e8a0bac17884c30876273a031c1e303c2018c8bb928d257e4724109821121124bb4219874d07e210e4216932125fa4c2451887472645018e8a981e1012a46ac16180630e9a4a4a031c16901e61d1c0f081e324fa018c86b92950c621bec0a342c383c246ac0b4928908820bac94982c30861025604a8437088205a40ba91c6886f07841758437058a10c626184308883078c39f82f1119e273c115843b8f0e278221bc1e3258a084497a409583c6078404a843708761d34369443b8e0e0b140f381e105c210ec465878705da0dac0f688f688770c74115843085c30b8446a443782d205cc81e409583ce07842198439012a1c1c16284c109d2270c4fe82ed06d61e1c0f687850cba2a3204ac43308720fc43a6865d23a24c1404a81690c1110ce2f485e1002a007432f80930e9a58ec18e8431058a1e8a218c9b10f0e2712213c49b01dd109635c86f487b707940f094c305e50f6602a87510b950eee1c988b8875f1a3453842e1863a26c2169c7870a250b4633e89ee851b005400e802309861d2c3a888c4846b0dac6a2422b898658fc0f6421f869e2392102c5ad0b9617242c988f483f3117c86e41dd862238d2039c0730bde17a42f085f315221de454741d18bde17a42f085f3012a28243c28a8e836302ac7d48e8681eb1f7422f83ba81e325ec48d80ab13dd02b62d5854f1c2902563c387831419020e1858317119d015602a95fe80e71e0c3bd8a9280cb27b4261405d8636130a02cc5af093a172202ac7870ef6284a027c1e303c2234c47c88e08077392402584e88073225cbab4037abee538c3b740358dea199c37b4001a45600e4937803524960004208906307ee495c037840d24d20fc402c4001806e00048314037807208149374001807249bc04a800124ea015490b806d006e49e401c926f1e6605dc30b804128ae48ac87581fb283e08c4323923b24ae0b447a58ee5051a448a01bd22b007249bc119821b20c653a490b4001807249bc01a924b245608cc10d822704621b548319217240648ec00090eb0df206c4524912280030e9493d8037007249bc01a924b29d249e4311800124ae109c215803b24c1000600080e324c1000601c926f0c4600d4000924a806f00e49378037040a418a01bc03924de02540278055242e01b401c926f006a010491582310b9e48ec93483a52a8a077c02e84e9006e14846d44059844e173c0209202809f013c02ac03924de086c915403b83ba49a201cc039242e03c401d9063298a495c02c8039242e00d492580552ac20e948b3927b281239ca02ad23b0072015490b40598076418c01a924b07e2016493483f529b6495a02cc039242e1d4491d8055842e48aa01dc035249600ec91d8a3b007648ec01c921700b200d4925803300aa08ac8b38173015901562ff803b846a00e6039954320c600d4925803b22ce00e491580f52246015403288210f52020c117840f0bfd0196032922a81eb03d4039954320c600d4925803b22ce00e4aab925707f2016c04187a510320196aa1906300ca08bc91d40f59e4e550c07640ad81061e9440c8e7301e901ceaa190630076459c0b294ff234d00ee31d803b2556418a01dc0ad007601cc21d842514ae49a2039c63b00e649a43a5927b0b1628f2039c03b09de223c52b403b80e600ec0e89063087e077a0e8c035249653fc8d38065103a501c3a8874d24d249ec207816d097a1502032c03524961d443a692691cf649ea01dc035249601ccab09203007653fc8d380ad20c611040ef926907e210b492b806507b6209440c944501eb1d3493d40ad80e655849019261006a492c205803b29fe469c3a8874d24d216ec93d816d27b101ce91d9543075e418a01ac3d920c601cc93780352a86485a01ad22b006a01cc937820f24065584528407380e602569018227245501ce01a807305c649ea039c07307e210c492b862707b2418c21b9269012a469c41d882b10f210cc93086dd29b1025630e83d920c601cc1f8843124ae189c01a804d1e663cd407a806b0306505404a80ad242e07e40fd82e10bee0b4c1a581d11dca448c1388ec8815b00d410f80ad247510c61ec9063133a108c039926e87b300d4102926f045708ac901956124760ebe117922a846b087490b422b844a48aa102c233245503c6523920280e700d4039923b015a480c116821520c6077c90b40ad8c3a5742039c035009a08d4115821f20c6480c90b8a2f0c3a559c09281fa806b00d4915404fa7fa485a01ac03524de10c490180730ba6495c31380ad09de013c934840101e210cc93086e1040a0f62078c03501e2013e05683af224601cc0348431240618740278437288e152c04940ad806a49bc2189203009e01cc1d7912300d202b421b85cf8462173a056c5d300e610c490183af224600d42fe843324c249bc370925724d2100431380ad234e3a2c102c82b10f2536493d83a5040902b6056926e840b08c491d40ad8122081405645fd806a03c60398431240618740279567282217f4078941b03f517f621892032ace12ec2e99257006a49bc9348401075e448c03980690c3a013c269927b0bfa1d64aa281fb0126469c15e816310b1174e039803524de174c32380ac80e701cc8314431806a) (q (ReplayFast.packedGroup 6 0x12f625e8a3e875f239c2c988f1075e17bcb078a210a6629522e2ca190a66290a1d7c59309e617bcb0785f30ab257a4a8283af0b2617bc2e2857b2bce23c41d480c1142e599434785e307ce493a2f9c5930bde583c27985f30bea0ebe52183af12b117d62c985ef11e20304385965511c517ce21d85ef89e6127c51c45e988e629f22f0c3e707d2176400783ce8ba70f3c1d945c38b8614e42998a6c8b8723b429588f28af314cc1d744f389e615063c295e914c513ce293877d0a9e15e454484f312de0ebc2a044f38af21df4279893d0b261e1454a85af09521722279c5590efa13cc2bcc5650ab215e429385c311cd173e17895748b8724a42398a4e8af30b5c2c985ad0ebe153c293878508ae2a142b288fb075e25aca1a8391291a287477c9426875f169c1d794292ebd15062b289008a2728dc1e644f394fa149c2b284731201130e1a9831327823a4225ec53908e70e9c1d6845f820e0f7ca8c444185e2213c27e443d87be388202cc59100b110ee2d785930b9110de4918928884b169c0d283ad075614b4403842488670eb41d487250a0510c60d283ad075615bc3ec81ca885b1f4c3ce83ae884b213c1d743db93f226ac52a43d98b5229a21ead5b910610ebe1d683a9027e13f21b9c5b32bbd0c6631688ea85e73a449ee898885e30eac1d6880685c3197424c844a83f30794a7580a281eb03d40fc42dd821e0792108c21104464af216cc47325050b5e2c989ae85ab0634aa242d3848a028a10ec21d2132084c94b421d8422087483542d1a50208a496542c380965a52139c27305862a940858b18858704140848b9a851b0c1c18a8afe84e72dec57781071a05005600a8738800f0054003426f802a247a128c01512ad022600a8088845700544814205802a24da0f6c0150f65079e00a895283cb005416e40b3802a02ca03dc01500f5078e00a88de83c3005486a41d1802a22820abc0151135055600a8892828f0054445412b802a21da091c0150d5903ce00a882281e300543c44095802a1a92041c0150d2101ce00a815480cb00540914063802a19fa02ec0150cf5015600a864a80a70054137404f802a17d2015c015005500be10a91ca804706f40df832d003b15c40eb4015809e574c02782f306ca5cfc3398057126217bc2f48015003a00bc0398023012620542a64027a2d2089c8b8402380a6013c17983652e7e19cc02b8931005e236c039802307b6078c00a81e5004e078431780df04e6241416a812f12721c1c04a865d0ea252bcb9884e90b760eba029c04f05e60d94b9f867300ae24c4017807303c60784a1f82f306ca5cfc37580ec805f013c02e83a3009d008e02783a3009e0c7c02782f306ca5cfc339805712620f6c2f785e903c60784011887f07aa038c40d84250f4d008e02782f306ca5cfc33980571262008c02e80728047013c0f18053087a00bc1c482f306ca5cfc37284f30dd6007401188cc80a7005400e8722809f013c02a80f300c603c40f181e10286020c03288f912f6014c155865d1419019626181e503c218bc1b4806481e3015407981e303c2050c078963b0bd2178432f84a5040903c6b1d8a1a80c7078c0f08397132d015603180550256018c02785e90bc217cc0f384c3028e1d7c1b9838f01e2283447a82ab0af222fc4bd4147809e018c09584c3063a0af4170890f028e249c4e78a1306fe130c2f4801d004e17cc0f0894f02ae04f42d491252eaa1f4408081070f8a27f447f8e830e364ebc4bd825114061cf48da414789860dac2f785e103ca078450d862f1a8a1a542548147143504ae03181e303c2015426181ed01e21e0425483d9287d03c600a81e5003a008c3af838f116d015602a837303a1018e02781e503c227dc15482a312e618bc3c38978809f2634095804f01e61cd4261854f063a2362027c063009e286a031c98d063a130c02a404f931a018c0f1801d03c2013c43f94ad28ca0152027c98d0256013c0318015003a009c3a687470ea201542d58e150b86055c09885210b262682041c08301e2273a095ca53131a013c07984c300c60c74181810113ee07b44a0812b06aa0e64406881127561f0411588c11292257c0a0852d02f908ae75e975f119d051e1ec86f681e729643c389f680a717a42f08015003a197cb1d8092809f018c0f181e101e6050c029805503a219744fb82d3009e14f4a46405380c603cc0f181e10286005401385af00a656c4098828d0bf103c618788d480a716bc07984c303c607840a185ef0bc2079411585652c7e171c2e5859101e2014c9d340f380c6078c0f080f3291a286c02a84c30b5e0c740a385930bf217243a888c710fd051e26182d7063a2724af440f3804e007403181852dd60054a0c83210b660b7c50d80550a9e38542fc85c30261018e0f1801d004e078403180f303a201540a3832d053205840ae8def058606243a3887e8587078c0f081430e7e0bac3599289086e45d20a3c37303c6007401381e10632055c0b085e70aaa051c35982c302861ba44ef8a588587007401180db03c607840c4887f0dd203b20a3c1e703c20c7417240f380c6007401384c301e60c740ab815d2dd6153caf48a1a81e317bc2f0801500461a5406580f112f60b4487d40f38986018c0f1801d004e079c0f0814305ca0bac16c832d06d61d2c39f81ed2b12286c0798e150b5e) (ReplayFast.packedGroup 6 0xf641ea801d021e046c08083a7075a0eac01184c71082211c425884d106e1e8408e80a5017e10cc4ac842d128510ce05f80af014a065c21281472216119421b84331489047608e810f023604040cb84bd12ce271c20f870d13c606144648fb7141512f6087811b075223bc09d841f0f0e1dec4a8848f12dd107e21289128047065c5398961084a4e8420f401d832e008c5398961003a35ac233c78713fd007605c80af003a1192011c197004629144b38467017202bc219801d1415119e0cb83a7075a58ac0de89c706da1c344c98441898a51247374433832e0e9c1d580a5017202bc05f81471326259433e89a708d63aacb2440238882167c1d683a908ca58ac233884f09fa04ec011843288cf0e9c1d68843098a1c343c389b288cb02e40578433028e52343bd8787142911061d383ad07520eac8868d6b0ae2029405c80af017e00744a189590cfa11ac419884d2e2a1dec3908b9d12dd00760a3801c87ab0f6403d85a7034a065c1d383ad07560f54b158e0d014a202441986c7086e1e1c4c9842d148910de1d383ab12fa10b44f843d58b4e0694220814513b20f544d643d980f61664704961701824ed438580c7021e106c1d783d908671e1c4a8441b83860cb421281d31232053420d8146884b0354068802a87b3167c0d2878713fe26cc1eac3a7075a0eac38683d4864f051ca46407b91ce24a41d7832707b201ec3c389f880f70d9c09f813b00f64e942cb801d12c101ee09f895b02760504885842500f62762212c07513b20e9c1d4923d09b6493a20fc77b14f90c9e1d7841f064e1094b65895a883f0ebc21287870b3e0e9c1d489510ef6110450a8f171e223c8420f8472885b19f423541ed8b6a07b2193c425064e1e1c48e4327920e10b449e85b507520eb42cf84fd10aa1ffc5ce89170e42173c19389890d822442216c4f3097910962cf81a50881106e2be81f880bb035402e41ed86ce0e240f6401d8712007488643d9884a24a44ad83af0f0e5b2c4fc43af832e296a0f3c13b2919065e0cb8a69075e25341c583d903ce1d24b0c41e783ce24a21ecc43703cf17140cb81e707b2106c2d3842d028a27a2216c1a30881106e2d381a3075e17d44a643d9875e10b4478852b0a5a28cc46e93c7136e5c444e841e7875e10b447883d912aa079c29695d311b90f66216852b12b6079e0cb8a69075e10b41d48b3f02760e9c1d6894d0e4214044278843098e041c08588e7278e26fa0cbc3af085a17142d281e70346065c1ec852b097a173c09d8725167e252a1ecc5a505e2213c1d788f112aa2cfc09d843313a1065e2e285a503ce068c17887d111e2065c75e89d0832f079c1c285c50b4a10b40d182f10fa237ec2f78841105e0f641d783a7075a0ea4295841b097a131c03f813b028a0404468831f032d079e49481e72c2e0eba0f3c5c50b4a0ebc21688f108ca2864492852b0b26079c27d44658b8a16941d7842d11e20e9c1d6859d034a11944198835109a2114233859303ce44344aa81010a56131a233c3af085a23c41d683a91242241c2958945167d11961ec83af074e0eac23284670cfa02949eb890b2a22241a2cec5c507b20ebc1d383ab0bde20cc23284670ce619f405293d712160d94a9a96a287b3121c1ec94d114d2121c1ec859d0b8913ee1d7842d074e0eb41d484fa8b3b17242d7859d0b96149c1d7842d074e0eb41d496110be617a427dd10d0202131c420884d0bde13ec0d28725129517a648388bd034a17a22f9c42d074e0eb41d581a31062173c4228725098e041c46843d9890e172c29383d90be517d639085ce8be7164451c8593075e10b44948a6907165ba41d0898b06c6589c4df43d98b2613cc24383d90be6169452a45f3875e10b41ec83a7075a0eac4188845098e17cc09d8b3f0bea24d44839611027e22f22fac42d075a0e9c1d58831108a131c08385f50b9e1c94b0888d08beb0f64b0888f28be710b41ec84bd126a584408388f28bdf0eb41d585a5101110b62168a4f2b8229a22f4c13f0881173e1d683a90b9d170e2df8593221a4f5c0d3875f285a28d4268442d875e10b42e185af03ce56c449745c38b8a10b42e188f1075a0ea42f4895512c2241c72f8e4d128e230c4a5853302820dfc49d885309f917a62f485ef1c9a293a2f7c42d125117a61c285c5085a170c47883ad0752239c5278929144204fc29984fd1cbe21544df89d30ffe24ea2e2c3d914a9170e1ec85a50b5224d40f389628af31de4aec442d875e574c1d781a307b223c42bc8a6d144e23b42e185a5085a258459f813b088110b62d28385085a37ea2bcd5b10b5e068c4ad83d9075a0eac2d488070fa20e144738dfb14a9150624f9458897b169422043d98a9e0f641d7c3af13f10f662d585d70b9626ac23685410b9611b44d584bd0ef20f622a0c779127912f62d584bd0b8d1466228804e87b3068c4788a3309160e9c1d683ab0cee0d842328833106e56ac40488ad14fa0f64405896f0e1a1b044e644f3834624a2220c3ad07521102239d3a12b0e146202ec0d100ba1c2a1d7c473075d12f62c88a3888e715942a043af875e239c3be88f108e612f42c8849f2c1e53445448a330af225ba25ec4f311e2286452589250b5a56c425e447389e623c42d785e91496249444695b10b8a11cc51f45e98b5e164424f945929a223f429385e91279)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac4084856a8bf316cc0a98815083e01cc21285f8902b0dac09381bc90231a746c045f9a7620ce42fc89189017533438c804e90134884906821920b11ffea088e2d04cd1f7610395f70c761bba3ecc37d0f9d1806906860124411efe305968c8f6715c4a4347abad5207ea3d4c33f01fe17da3d3c2e304d10906ab8975c8147090405147a5808600fc2724319960e2cdcb3d8af8842b0c6494692bf042a4c6a3d1d69704d51c8e931920d04364882168c77b1bc90876391821d05a11bfe2c386fe82eb05ac817415f82be40bc828817520b11e862ec93e88f3317742f2865e8f13516c3c093910d924e5a3c0c6c30daa4e4a07bc1ab01ed1d6637a80350d711cfe3bd8bda8e731dec58f4723843a41ea30bc26b0c2e099205ac02b016a028a384d43119451bfe25a96b71fa2013a37ed3cf2d911bee15881052d8d1be63bd8d788da71dec6c146c78832103485146b38a761f3a342c1550d091ab63c3877b0f06365a352cb971b12388458943e18ae615c439b909f0ea60f841f2940a8d3f34dc69983b91a611a4637a86f30ca20252346c68d0c3d1a3e38c86570eb91a361e5861913cd1a162a487350ea619742a484af0b621cd4508867f927e4edc28d467b8a3e146c0a894ee8bfb152439b85fc8ce319443748f408cd7559c13446598cb219ac1fb87088cd7494420890548cb348f4921840520a5192e021804d0331191e18289328c83498c927840520b118c6a08860f20c90ae615c96368c5b19ac04fc09f08a9189e1c886830d120052311c5732a990bb6338804e85cb0bb43a182e485bf1d4c16f875a8c3b595c21787bf26a518262fb80a283e707cc13445ff896a147a2fec4af02aa065c1e392d68bf315d405145f5a7fa561c9e645f3896a1c122f4c021096e5682062c1510bd102d605a80c48bdf0ac424a45e9829600aa2eac77b158d173e3c18c2a8b8b1dec3c18b428b8726ac59845b98036003c09a459d81e21a9c241459981061bca0f6c1ed052115be078970c818b031401541238e5e048a29ac10902f9140e37f80fd09711406a33915489fb16441d740098ab60022263c4c71b1e1de46c844fb86da5bb2279c5a31831136e5b782011715132e07f802a898f1df43c28dea803b00743cc44bd861a353a235c6f50ca23d0207ac0f50fb9119e08281071a3d119638696c8886f0df409e81072ea910ceab98791116510c61bd8988883731f40f58d1687b71dec3c18dea87ab1e1c6be43c9ac66505c03b910a875f1594afe43adab2a4f5c2c981a70ebe16b4a16894d29a2248c51a85c32c4a16321d5c0cd0ba90ea63998604874f1f443e987930ff25b4a1b9c20106160a8c95b43018cfa06c2178c0630ded017e18d805e85c35b3ca1841ed81f601dc0ae41e783ea55f401d40b38b2a02cc1e495228253190c0f3411d896a013a044c6590ded007600e83db14d100761ea83af003a167c2d1808912a226ac4b1401d93a60f54094811d003a068c1d583ad0ade1f6452a8ebd12b504a6044801d03460bc44278def0e420eb41d4812883cf4fac1f78075060107062af831d107a401c38d861d0eae556c07889710d461a1472441978e6e1cc4027412983ce140a00ec197003a296a089c3c105c1007600e892880470f0424d977b08f9007600e877b0046044c09481c10a6e14c453e89ab14d9070648088ed135614a44794129822604a43c388d6825314dc23341138a4e1e1c2dc81c111ae285429d853113d6281409481128383239c29383ad075614ec29881c106e626ac4b181ed13b90dce1d683ab12de27a40f6c1a52a3650c20e0c1ed146604a45444113942204ec4fc895b06ee168c218408987220a6452a40078722001a011c1c1003a1dec044841b0e0e0dcc22b83a707564fd472694b9014a044c21988ad106e11ac33e802288671e1c737897c82270eb41d581a50b46044a20dc08908ae149c1d683ab06e64fd4726811f29723eb427480a50f0e281421b8a150b3e14bc419878313d6202450783c3034a03cc4a8437394fa123c23341c1803a1dec29a87870382106c50a8a332ed61e0c54a41c1803a1dec25d878706e6149c0e0841b142a38e418f896f0336168c09d89e906fa10c220dc48f13f10706383808908ae0e9c1d683ab020213842658f11108216e4404408983821e1c1b980890e1e106c2d189ab12a1106e38785b1074e0eb41d589ab13fe27c44a8859928be06944d988090e6a1c3442084cb02025c2c9d2408986e6149c5258a1514fa166406393df0a6a443405b8a33021e022418f964500550dce1b9848f151214a453e41c19c9a1e1c70489f080474fd40e094b90046250a1f1c1c12972008e197832d017202bc01143c58e1603042cc80c7021e106a1b9ca050a5227fa094c5b31cbe12bc2cb81a70252557c9d284e5037e1c5c1968335078a1bf40eb809b00e504a62d984af022e04a42168e9900e600ac1f18372885b16cc2578597034e07549d8891900e60cf4a60401d803a0f6e3bd83ae87b30db4aed401d803a29a41ed83d58f0e0eba0a9c4b702a6045450f411d935627e203dc6a70bcd007649483d900f6007472693f5038252e4197832d017202bc01180a5032e0e9c1d683ab023a29144b38993034a169c33e8809106611aa08ec0a5075a0eac2cf8465034a044e3c38809106610da011c113084a051c0e9401d80f6) (ReplayFast.packedGroup 6 0x33dc41f8cac836706cc12e96cb0da51f8e2ae8e1084bb21540d9825d0da51cfe14e814123550976ade832b04ba1dec0ad853106ce04641d196f90e7e04fc8c9919d231e1d44113919e8e7f1cfc43c8bd084bb056c08c877b184e357c6718c8d027a0a748c941b390aa06cc369838906561b041d183a106060cc4467882b04ba14c43bd8d55190605043f18b9f16ea080414e80811ddd1f8e46087c70f8205f40828d1c84bb1dec6aa8c83177a21d469541b390aa1b4c195877b0b42375412e836307360c6c1de833706e21f8c5e88b5717b619f4055823d2cee1c1c0d947e3827e23b435987d10f8a229c6418e87173e39bc2fc87070fc9097660f87e304ba1f423f1cebd1aa909763e28895176106ce1ae83632e960ba40f4810103661f243f1825c91e71c34b68485590aa544436948d186da02fc46848e5828221aa42ac32b10aa170c36948558ef6168442a88e490d70c2425148558ef621ac369839b183e21545d8486b8ef61b4c1b28c1f1762336442a813f11da0e041de831b0fa20cdc19c87c5114e21aa476d431195637ea472c5a11b222ef46138d5f06fa04f435997551b660414083865d1a56378418d871b1e851c661b680bf11c9187e353804e84db03cc38c86890cae07c430f929904da001a218c141086123ae75e8c4a88cf119c5bf81091765239e433888927562d444c88b8a91cb52349d0818d00a606f224ac37b092923860a08def0e4233dc748898906f62daa46fcce91d222e1246ecb551d222f9246dcc97020a2db246ccbab1d22345a46bc38d119d2346a4d8e6b037a15c408a842511a112561878494900b14c440248d5871208fc46748d38f06374a468c1d513060392001c00301d9233e06c88cdab962592465c0d912ca569c44dc3312b9522264348889113523262bd8704918f3c4c04148c18d82544444a45ef8ef617ba449c77b164d14d618485348657224c2d984910655224e4608893118b1dec59848c38f06354a460d64b0655224e195964b1125194e35486529127224c45ec7870da522b611f862e9147034c06b802a91270cac1c393e51125214e2d1885291371f1444d488990d25cac44448a1a862354a44dce911d0e2f0a449c32b0ef6224c4d58bb091271dec4d58893183d22567488e871891224e2d1839b1356215642a8d54911704f41be88309113219c43493ab0f8a50c47488c3a910f03ac076803d01950a161bd820105091e3e0d1878e910b08f414e867d06f6080415881eb1ea6588a40cca99156a589c560432b903226ac3bd832b19b121de74384892edd21662468bae8bdf1e0c6e4432b86561dec40c89ab164e173c63c8797174e17bc60a8389077a353443a8d128bdf0e042f7479798f20d9cade88771a2517be2d18d4d286204f43e897550f8a041402f83631a25173e1b29511182a35342d194310fa21f1402f8ba70b874f9419c95bd1075017e7488e211c3a344c6e0810100bd0cae3bd88191356170c19585cf071216cca88949d0d26505c3c18c931aca19f43cb432b903226ac2e1877b06561a4c2f745fb9d0e02acab445ef8f06324c33e829d24490afe1af867d1d0e02ac3e187c92cee20043f182be86570e044d585c50b4606943c18d6528621f443eb87c52b7a3594697835b05623a441958bc1047620ea2e1c81913561dec59885c3103226ac3bd85ef105656f44d585fb06f635522fdc9ab19060d7c43c823d1aaa21642fd487986ce5b2c5f38877adf2190614e96da8bf726ac6aa8b57173e2e0c1c485b3091214ec2b5949d0bf62ee4b1985490c8121661af81a31d0e1f0c40082b11a3917bea8889ab183d170e40c877b0b860e042d181a5135617bc1258859286204f43e886b3105656f4b7d8d0890b326ac6aa45ef870226ac42c95bd0bdd21ae1b097551d06040405282e92d5a09aa42ccc55027a1acc4158c6c8bdf0e042d189ab10d60ce441d8d55286204f43e987f910b22e0c18485ee90d70d941c085a313564f941ce83031aaa50c409e87d30ff221642f7c5ef170521662d18855a8621f443e28e911a39214e29b8888909f14ec2de46b389121aca3acc7590ded20ee1b380bf0c5e5c146b5482b894e20ea3c7c23d0f1d190629d925910560384a7786e90c81212eb7c943e908f19cc2fc48419b4e56bc5cc483b8cba17e43acc9750eb120de9d587098e122b8241acbe1169e3a4455f48338d123c0a3c0c781125a44e413d91328cdf19bc22a482ba442483413d92668ca7194c37a466f8cde0d2a3c0d31925b609e489e40b58bee02d2011c59500450b560c482d48db71b6c3c0468580f61a1237dc3590df516762f1859c86ff0dfc41541398d5a04e2143c391050d138e1828d428307060c271482b828224ea40ec58f114520663c3881d1032209e6b788238912359a40cc81d161620644114825904a179a411c82b0cba154c4118bf90b761b4c41387350bce01ec69a87530d46202c4448cf690630414baa482d803a20b2417ce8718b120ae6c0848d1add20763c386d3103a2c2c5fc829906e234d409e87cf0a6e209e2f38d7b0f063604412c07b0d461a12411c5a317f12086bb28b84903b1e1c40c481b95923a1c54e4819911a1b4a40ad41104d11a6e0838cf88bf3129c34d442d96060c1457941538b2e16cc21680b9123101ce2d981530bf202e4057842500e607522b5c70d0612)) (q (ReplayFast.packedGroup 6 0x51c404a83372d262bcc594870d0a691e5e185839881eb2cb418c80f507530ea4585459b8b360f9a3c7d28328461bda3a0c2b114010ea63be89a9166106c61b58ea9022a07940e140fb8d4e0ea207ac319165a03d4585877d166103d625482d7036226bc9d095e90b1e034459094350d464e84770948d1bde14441c885ad293a06a43af80f328ca1d243a096eb031a433407d83cd01960d2c07a972506dd06c659082d703622b2440d8ab3153a2b6c33e87c301564eacb3b8ebd0e0e2b8c16a854f05321cd403d86a3066e1d4c2f9848883632c2c16b8ad10cfa06c4554449780e623420bec375060a0ac424b817c8e4f1c9c36696c28e4f489c36f926c8df34d849c6840f217d1acea0293e32e39166e484859a8ceb5cf429189808bf7422c97f840f2635175e5518b0d02162bb22e7c08d2e7a148c36f850d2169166e31f93fd052914d65858aa9160626145944319965a12ac18c8b250ef22c9c58083ad154e16b42f895b115e22c8c1838932863312ac18c8693165e19dc3bc85350b362b6457482a12449166e4a683a3244a1b7c3a3926a8a6b0e1c1d192250dbe49ac3a3958905562b6218cd5e72dd20e8c18185352bb22ab4ade855915f20c643868b368a6b1de459843ad929a16b4a16875f034e164c9eb83ad0bae534451a9650895712ac58544c58a9e172a255c785165d12365758ebd15e90b5639a860485771de43be8b12806300c416a82ba8913195c02742d580be56bc106c031041a0aee3c38d6e841b0b5436082d500be523409d838b0b6a4ec4a889435013a1a646f7849103521d7c018832b05760d2c1a6818d03ea131429884ab041a122418484a3091908362da8491071652746f7820d01e613fe32b943e898b2e8c6398cc91a1a1e3c6a342d580be0e2c1de832b0062017c16a8531098a05045d0886b1a151316195803100be0b54298844d095733ac1708b86891b1e0c5d244898f06344216ac38b077a0b5222cc75f072216d438c948d293a4e8477c818d116e0274a1a444d828204fc5f642d59a8e2e8c60884891a19017e018877b0f0e35e402f85cf02321e5c667405f8f0e017c01882d50d821be216ac2d500621134298877b1a2623946a643dd848a00aa02fc03108b20f7416a832b0b4200c437c836307361dec47687d10f8a017c5d343dd80620f7422cc77b18290f7616a803107ba11363bd8ba687bb04fc298877b1a260b86082831512fd0b5619580310ef63712018c787006109b6189834f073105f61a88375131d00c63c1803102fa3602124c7c302822134897417d84925b2c3c1817d049200c419582d51ba614c413686c1291a346c42c8d53027621aa136c5310b3e1b041368bae85ab5444124c783006205f412495af1b0109260be8031049209fe3c18d8084db16f443487c511063a1c62342498656234c298859f0be2092413687c510d216f42468b5517ca23945f9426d8f062372124c531027e09242cf848d11421f443e2848d10b23a4468d42498f9e0df446141b38f0630920bec03100a71e0c3bd8dda806306cc0188053065637bc39094350d4638142da839103521d7ca46813b1df2063422a817d0e324e84a4e8a1d049210942cb88b701f62c3c1a5834d04da09fc3de8cf71a6a14d46bd427f909a37cc6bd426d9962317467d8d391b0a0dec11e856a82fb06cc018832b00a638140be8cad171e31641ae867d047a0a742fd425d905e2e3a0becdef0e5e50d43538e05012a09b42fc88271afa167c29885bd10ce21a43fa87c511c2237a081c3610cfa08f42fd4053ad960cac6f794350d4616d41c8875f0b6e4e84a4683a309ae18b40c68053143a1d0c2cd80f10e921d1c27483c305aa005a02dc2b1092900c619581b304ba09fc17095af0e122fe429895af1a6a0df43e7882300621c8483384ff1af612ac3f140318a620df43e788230cba27d475e87d30f3a1f043e888430d6606942cf88350d461a9c3f28d7b095a419c47788070e4e113422c84c500621c1c33a403182fa05fc018810300b620b41ee4835890e3c8a170d5af1af909fe19581b304ba56bc6be85310b3e09fc355854d104e16f443393ab1a6a3af45fc427fab5e1c245fc85310b3e33dc69a827f05c2214c41187211af619742ae83210eb520aead78bf88fcb05543f2425d865606cc12e85f102b635f43848531233a20ac66d87490e8a464c8ca8231233d20ae0d9825d0be20cac0ad8d7d0e1214c48ce859f195a2e3c5fc827f0702208cbaa855d020e35ea13fc5bd0f9e219c1c0883684bb0cac0d9827f04b91c260a0813f17d10976384859f0a620974355854d1f22209c41585bc8e132e4c5fe8cfb1a7212262d1888a84ff0cac13f85310b3e056c3b487092dd21aac2a6882b0b7a12245f58d3f108221ac680482b90ce22249d58b891d7a2d3a384c5310b3e1c24243848910562f845a788e517dd20ae4158c971946236c448482b827e06943b483811bf61f44421882b17122df442088f306b60c241588ba9074e15748e4482b9bf61f443e2971b1d0e3404620865d0a9a17e471080350d4e025468a81550e5e1f962ae87528e1314c42cf85bd10d21f1443393ab0b3e20d4b83870884ff13cc13f96e90d56336c473854d0e421f94244884e8fcb350468282e1181109fe5d588d91a9e306468b8cd306c21f0c09e8309056209fa12ecb8f17f2) (q (ReplayFast.packedGroup 6 0x18c3538771066e0cb472489bc8c9f397c5c7448597f212141c08dfb0fa21f1432786a51721193e6fd87d10f8a38845c7448597f20e046fd87d30f8200c42428101100a193c1878d368c9f37ec3e987c10fa2210c327872109de16dc402964f06061c1c3aa87570cba15a249ac7870f062c4a499c77b167924c63bd8c26925f1dec5de492d853a5c2200ad5bd00290b463c182d09253022c3de49139226307a137c26f033d249e37986f5124b194403149138d3a307200ac3d5002a246c3c3832b0aaa202c3694015802a0f520cec65d0ace0244ba2875b07de067200ac9251236045c3c386d312260da4ae680c310660052141c23d053a0a0a489c9130bce1a6462c8b0b1a6a26443f5c7eb0509249608889238f0e2fe2490c339065a573248fc4a10186109c47f480ba99a1cd403d85e70d46202c02786570ea5247607580690125246e3c187871b01109e048842691af197446b4913863a01ec0e985e7109b1a8c40541d38aaa35b208bcc97022e17c43bd8cd88223244c3608111192d045e3c38cac8223074c0888913022e5b2c48d4117822e244c2da9617123a523409d8391293a04440d489ab2dd650ac76c9511116e03f41a696630b2a2df43c18af919e234a469185311099247608b8913022256bc48b891b841a2bca48bc5b51bde0e8c250942b0d4e50bc3a382f09203128448041178222347408881170d6a346c34e82a5244d045e08b81d3aba6244a08bc1111226544446883a30eee0f2414e81170942017c4854117a87e487c3a885bb2441017602e811703a64ef40734913822224463c38cf68eff346c3bf8d1c921f050ca96940292171dec57d49038ef62e0a3bbc77b18911a1e3bd8d1c84931d14b4985688223240c088824888b304a4a1d87768493240c3c385f1161617c42da83910ebe223422c820d0d0e35f41248595286a37bc78e8a1c84933ef412446878d0e0832352ce211af509262cf87831a7a1a941248d888113126404449078a5235ea482c5290a5e35a2481c7870d821b4a480c0c10e16001c01f80ee91f70dbc45b44fb894e23ea05ac3d91cd613ec0878575016923fe061868b2e7625a247dc0911ff123b64cc836911d90446a4693a101a2051c04583910b6a52740888865063a06843dcc7b928051a1e25080f30cae1a1c37b48f986163592121c3690d161284ae6824319fe1ae431a86f691ef00c455448f58aaa074207fd3b52c5602e405780fe83a3074409081d1029e022c0cc48ed863a157c38d89b90eba1d5c15b9688838f069409e83a7038e09e413a961c91cf1284061868b145a25a240bc377102d09360d2837d1d7a1f443e28793049a3a0a45bc1a90ebe0e44a1a8def274222dca4648e181da039425080ca91bf128406080ea91bb018c28c48db8d561bd246cc4a72cd9235e2539744858f0ac41bd82c691970e2446548d389425c0a468c1f72d522342265c08b031e132a468d61f2b2e1bba41ac83525121924a96959328050966a318258919f527c2ec93d091870514afa94f287830ac41008ebd028a57d2011c55d078250cc228847f2c12008a0a9c05d02a5146623f941d078e146244ac6c711292306009800f02c122de04e96f08d8f22dc36386f8916f101c2098415214d22d6932905d02e6458242dc07110b61eb2453d15d228205b481748a1a17e4ddc20090b0912b429485e4891809a0f3a110d0c92732088496f488983d62f32441d4c71ee21c7a43cc011001e266a435cbcd03d62f8a376c0111c890bb6376874d0e8e194432b87710ede0cdc19c857b0afa1c1417640158672090c00a483990720ab41518ce4907332cc1528d928fe30634a3344cd801e04ba165c2cb077214e43f8883909991db6158876d116a577242cc5d927963d0242ac077033d0746b2e82b5084903fe0a385730ae2075c0ea833701aa10940e880fe909f2754a1840d381a65982426c30f1a0d0d761ae9630905f20bc6ec48418402335241bcce70402358a41ad2ef2b2e4a22417c69d19a920b62d48de89047169c6e8481b8a5a341a271c13d09c51eae3d586f0903308fc4e5441f847e235a05ac0bf084a107c0a680b48fc7046c0df47bd810a00aa3cbc0910ace5d22088c111024200aa3c7cc5f01562e5229aca99028a2a82246caa901562b4218cc651012a1e8a07ac6ab19b61ccc7a0400386322cb407a80030d765764b7483a30a9e0ea63a4800106c72cc458187251655000e07a8b2d00060c620e6c5af2b61000e29a81190d7612a4aec95a707460d8c47885590a9e1d443c7859b0dee587c0018acf15e21e5c58a40038b3656d425489a907522b4440c85a9070a1ef474387c32756073424681eb019a000a3deca9f154a1e5e0f580bc8a6b1aec25495d907461d243a8894d0eb10afe11e82be87532b6457d8aaf2c4e2ce207acb2d06320ea407a44e78b1e139a264c6570d121bda0f7c37505461e5a07ac0f5161503ee38684c881eb2cb418c80f50efa579c25481ef01f62ba458482a30616080490c95e9240a1d44afb86f481f703ec34480f3157d07beaf384a9166203ec29a8ae081f703ec37986f70d46195c078804f2b120cdc19683392d26099c3d181ef0e263d3cba3857305d21d44af845358b5a00dc07d81c50d121a0c04a80f10c0a14d4a66815b16562c0c0a282a32e1114d659886830d121d7c2d680fb01e2) (ReplayFast.packedGroup 6 0x1ab212ec08f0d5615347c8802b0da5023e26f808f04ba19d43c384ef104e25cc2cf83d284bb1e1c01584df011e14a40e0855f0dfa129c32e8091089638f422985bb23ee09742778ebd08fa23aa37ec59f09de209c4b985bc8a53219c43493ab0f8a3af438b408f8f0e13bc04786fd0a52137a37ec4a70cba02442b388d70a9a112c26496ab287514a62cf8905104e0f4e4a585bc811f1e1c26f802b0da6129c32e80910ace235c22593e72ae214a418e868f011e0f4a294c4ef2e5214a44a18b9119f213bc15e87e30f864eac75e88eb2c4e34da369c9050b3e209c4ab85bc89bf137c70289228d5b254c07ac24701e9096612c8bf88ceb129c32e854d0992241a2f7d51507d2171603a80e489bf00ac12c892285a32d345fb8bfb2c4e2f1a12cc11103e60af447d402b80560964b0b891a84b3096401582d100be1712168c02b04b256bc33a42598056096435696172c6a393441d831f0bde0cdc168966b0f061dec6a98d2f19260ac4183848f86ae1bf212cc48f0f0e09fc015c02b04b2585c45e42598056017c12c88c4888347248d7820f044a46fc772904484b3574c01588bc81cf1c34220402b8f0e096425080c100563514197832d0662165c8098155284a2372015c02b01ce019c12c89012b5e2c2c69a8cf71af6214c5fc40e784b2240425080c12b5e00ac063945f1a8a1c2c198810f01ce03343c384de8b2f1ccca9944df97f232b469a88c319ed11f60f58ce884b30964ad78787084d09663c395af005611f408883e3016a03fc45b834d195a35bc6bd8c590e1a08f433e829d04b111f6415802b09de11f4048879711ae19743de84df2d0e281a23ed5af09de209c656897307021f3c0a28d3480571e1c08c827f0da604640158959084f00c4585402b8da659042be85710af6336c39086ab0056046440c93b5084e33dc5fc8d6f18b219f42a68d350b2e05146bd8df310a21192213c0c109423824063842708fa580437945978b2e52e2369c78702321b4a015c5b700561074463841d023225fc09c495592aa2d9a02ecd45065a1c2c060805c92ff036446f49359d7a24d24bec4c901e525ee06a910b00d603b24bcc06702222ad2483c0350d4e03c43f248d391a60244061868b0cba235c07486f100ea50ec277801511cd16562ca80c30d16239ca0e8583138120464088d8289c3241c6be419daab602443de84e1033925ce6b3852f1af925be4088cac92d7053c0cc467b8e6a155433d85e6918708041588307118507ce07993a1291a035406886890292051c02a81f29077383418f9619067220ea461c37d1185259e1ac970091ff0ddc1cc4719816a1c62059c00f016507e600c81f891a7128447f46c78a4e1b1a416c8e711a5168e2d1882c9047168c411403182c600c22cec5d90b39258e08b8c9a80cf0af40334015857a005202fc16300bd08360b1820c874f0dec1d3456b86b615aa2f4c1ab0bd102ce00980b283f300840fc496181c24eb246cc1eb1a4909be13781a08dfb1c3433e81eb0df920162d194992d1509660f582588f7b197446c44538122129c40240e788a61ef4073491392262f5a12ec25d0fa1257e08b968b195d256e9c8936108c64412402c65d0ace20124acc4a10d56336c397892692af21a412ec7c504b925560f58b8292a71aac2af96410af615c42b786572cca1bba46dd5b71f4a0d72410c6ab11b62524305856e8fc71f8c62d968b18791f8e743974d1ae2042c67a4729969a5a2c5fd4717904234ca12ec25d1add165e2af811f0b2e1ca427287172eb1044e2af8091022500ae248896501b215c42be814d029207940fc87e300550a0e1bd828292a307ac5ac408f8242023c0d0494f88aa3e623cbc31d0f2d252e43393ab1d7a34d2475c8eb18b9252635586f2928f0e3c07a4945852e336c19f8331048e560c078419d894e06724a1cd730a5235c244bc0492bf1202644b8809283d25064ba86ee927f01c4b0243dd92ca05340a480d9071a022c1ee493d8316523249dcebd1605148e3c3852300620af4033839b161524e63c38ab8926b2c045508e8715951c8e39192208a4724d415e80670a460e3c3558cdb1e8e1ccc0318ebf01e2195c3774523857a148c0334937857a0e6c0334935857a019c1cd891a919b2af454c8e87156122e6a53809289e7167c27948098c8a1482391d20d0e462024107958f23f1027604e88b8851f4aac14a4289851e0a249d680ec8d634e8c35848c780be231233ac0311269148e1cd88bc8a1b1574ae744edae7a19d4291850d09d9210e1ff937e900b112422588971c9244fa39ec22f046648d2364c74b05d516661c688cc89335cdc7a6417582ce05d2012c38d035208fc7518369118e0092246c48d1641022624c865300c602242cc46a5808255da1eec3dd04151a0690f822724b5193e8fa864f0d861b249cc464fa73a1b549cd41ed867e07b222cc07908b1055e0ab81bc8a331dec59c44858ef62c22228c5dd0bb21cf2121c77b17e9019eade87871616246c00a811702221e1c018853117f20e0409f8dfb0fa21f1424287cf090e019c345871b0c9e0d8474189f3014a0f1c121941d08a2160c7ed871b01e21dbc7a786a70a31019e2988381027e00c43e784871bf61f443e2859f09de1dec38d864f2eaa3a0c08080a51ab2360c1e3871b02b6019c8d284cf0eca468434080f11e9e)))) (q (q (ReplayFast.packedGroup 6 0x35ec158823d0f965a2a088c35b17aa2f1c5f48b4d08ba1ca207ac01d0056019c6be85e70d461a1414c8371002a03d45fc85e70d461a1414c837106720cb439a85b10aaa2e3c69a8d7b100a22ac09d83030a3e074c3ad84b50cae1c7a07ac2d11ade03d45b58caf2c4e30b207ac1a5171e0afc62c40678f0e00ac00e80f504ba3514196829900ce34e207ac01d002a1d7c08885550b621cd403d85e7053203d431186a3065a52f428f8e6b0bd2070c9f384b52df2079402780850cae281a088c01d1af903d614c832d0b62052c0a881e5038606f42b98185033a19ea033cbfd196231740d2802f86b60842015c01d111a0f5200ec02b005e0e1c1de80f5003a019c3bf40f58f0600ac033838f003a00bc1de8d1a80cf007403382c90f06354c1798b2e80cf1e0c0bf402b803a014c1648067005633b401584ef059204440ad8067005e007407a8141022e0e2c9dc889c81eb1e0c57c402b8592007401582e101ea096456d8bd316d214c412442598f060bfa07ac2e1005e0e2c164801d00564ee407a878300ce167c5f98259160e0e0409f883081eb1e0c277815b040203d48c8814115890b8601782c900ce007401595111bde219445b948d0e420d3409d82e10f0632a417fcae716e60bce29888e485c31e0c6a9837b05fe068c17982e085ff2d9410082f19e020842170cad704230a7410842c9aba600ba12ccb731702354c07a8b54842307ac11e837b05620c1cb118765059105fe00e802b175d03d618383c0805f246c00ec01d2ba624dc00e802b005e03d4473820d2ba6231207ac02f003a574c015859f01ea129c250820d1126096409487390a5e21da07ac17f0422007407a88cb005e1a1c3bd8531183e092609f82e082ff0844015802f003a03d44658249027e14c4ae984ef02b60bc44c887d30f82083441682b3235646bc18791ad02fe1d4411991b084230074ae9802f01ea232c2ea802b09de056c108848512160ac40a2802b04b20d6441683070e822b640f5824d2355096e3bd8b67053a2dd2124c77b16ad090e29388ba81eb03d4017801d2ba600ac277815b042220b41248243027e14c4220825b05e20b843bd8cf285e31dec5c6425b827e14c42cf899106fa0c3c3e887d312561f143e087f902fe020412d81170402125417f832317063424a87855d1a49096e187813f00b61d040828b74848714c4121835711ca1dec5f34249890a175448583070e820f045744211841a224c12c84850baa3af43e887c51d0e04a63bd8ad881eb00bc00e95d3005625ec08883a3282e03d441681290a621222094cad1091207acbbc40f5841a1d642428ad12b2e109a017c02f2dd20072017c01d0716574c015859f005e232c355895901ea1534106848708a616f42978b16805f04a400e859d2ba600ac2cf8207005e121c25384a1041a084422985bd0a5e096a108d43527421ba40708016805f04a42db84ef003a16741c595d30056113c0ad848d105a0844124813f0a6200bc1708cec805f14c42db89912bf600ba124c531040e09245e28bdd17a607ac14e83152d7220d494682af05e1092629888e50282045c4968bc2842313bc0ad859d040e16dc10885bb09be24ec3e987f9160600be0a2859d07a6081c1c584ef005e1104b16890f065e197412443d380c60f4a017c303040e0df40a2844105e21d44157847d05f2083c01744df95622adc55984df07ad0846103859f23ee137c49d93ab10ce16f429782111e7e19745778add07822bfa26fc97903d62ac2246c20d157e2c0c75e87d10f8a123474143c187020f02244c7230ea250fa12dcaef06c2096a229c86710d24eac3e289351199113e2ce838b0ebe574c2da8def286a03cc48b93a1291a50bc1d1862d0fe21d0c1e98803143a1854b584129803a574c015844f0252239c47b444f8716574c46586ab12b203d42a6820d090e2a945508a990a6a14bc3ec4129803a1674ae9802b08a6081c2dd81290942113a229c59d2ba613bc1038129122e20b40ad8aa906ae04fc2448453062a46e48e3820f235912265bb8b5b125a045a229c13f08821d4423e895108a607ac3e98b5d0ff2016a23ed1ab2352086c8d84357968a2d245a58b4706ae1cfa178c74f0ea2509417840f581ea2082227c3a32ba6113c2988aa8889f574c227445392a25c1c1abc1eb168904a61068129153e0d5c54d444f87164ee42ce9259299e1d3c3a8832f069a509437b80630251109e0f58ae107af0a74100927c84b7096c58a43c387863baa1e9c6f30dee0e9e351848884b72b3499f8aff15ba02ac158837b047a0a7412d42b38ef6255212cc77b155d04a61068aa7153e2a8454d88851539044e2eb80a90d3503ee18e8a2a803b007445e40a9820a04245c840319d7a05140d2834f043e0c1415883a6803b007401580310f0e148c2138959171e2c2c2988cf711ca20fc64f40318f0e00ac00e803100ce02a4473836f17f2239c45b40a9803a109a018ce0512b200c449c40a7895a03ea047c1291bdd00763c3808f04ba00ac2778259003a044c2708452803b069412e895908ae167c5c78cad13ea31646b38d3506c20e0411e81451d7a1f443ea87d30f8a1e4c3f4879d1d060ac415980a9014e33dc0e08d7b095a23bc40383d7003a113c332828484bb2564250859511a50966015808f12b20962047c08f07a61e1c12e43d3871e) (ReplayFast.packedGroup 6 0x5600a8bb48fe30054b5347e9802a20ba3f1c01510811f6600a88388fab005441b47d3802a2222001c01500051e3e00a878e8bbf00542ef47cf802a36d23e5c0152c251ef600a8f508f5f0054b3e479d802a5b823cbc015202d1e2e00a953a8f0f005479b4783802a3c622a1c0150a851dfe00a8d5a8ef700545614777802a2b523b1c01518691d8600a8bd88eb300545724741802a36e229fc0150a7d1cfe00a8ddc8e7300546534729802a33ba391c0151a911c7e00a8d3a8e2f00546b146fd802a308237cc01516691b4e00a8d568d8f00546c346ad802a337234dc0151bc51a1e00a8c888d0b00546e84681802a308a33dc0151b8519d600a8d8c8ccb00545a945e9802a304a2ebc01517e1175600a8be28b7b00545ff45bb802a2c422dbc0151ae9168600a8c448b3f00546874595802a2bda2b5c0151a41152e00a8d268a8f005467e4541802a34b229dc015160914de00a8b408a6b00545554531802a3142297c015179914a600a8c5e8a4700546474519802a2e52279c015177d138600a8cca89bf00545b844db802a337a24dc01519c9125600a8cb2891b00545964489802a3652243c0151851121600a8dc688fb00546734475802a324222ec01518d1114e007801b0f5d113e11f96c12785110620190a8884f182ca7643db8ef230021eac7610ec6013a1e0c35505460c5c47f435386a64f04a8c43af840205148db412382460dee1c795888247048cb214357865a54d21a6c015177e358c69686471bc50cae4ce922e849b164c754421f823a00c63c2803083e7005462887251911077635d813880630b3419182cd041a00541668bad002a0b346e8801503e60b3417f8f37065606cc0ee8f91037e00c466a41dd802a0d540ee82b10062087c4c3824d0e42336c61a41dd802a0774628432b802a5b841aa832b069a35241588031043e09346658f9118e90d3600a835512b2239c0df82b10062087c1268c34865700546098bf112b2239c5ec817d179907ce17f82cd03e60c8e00a8dd683e707cc47d4307802a2eb217fc015059a3f12179c0150efa34b2166c78505e60b341d7858f2c76354c6e686471a350bceb1d8785175d0bc666295b5181d0b86b1d8dd285a3038cb4e42cd8f0a58ec22d42c98b221502159c2a92db50a2603a943a84871c34121427f8b2211d2063c0152c8d031600a8fc4816f047c7d694b90a963a4c44b80c703321e2c05b80c484bb2254363825d0df2102c9b4425d882e5d0212dc01518be07ac67e4259802a21aa127c0151b45052e087814b0331092637287a2841b005468c41db802a372a0e9c01518fd06fe00a8d508367005460d41818f0a1df46154135802a04d20bfc6790cee315a0a9c01519a904d60f58c50825300546ec411d802a35fa08bc32d03ad01760a9805c8167044c5c740238936008a033c0f90269017e39a954080a7179c351807b0b62197432b811d0cf50076a349599037d005600a811700a5005600a801d2ba60cac08b852300be239c3bb8015003a574c19584a10a4620b408b805f00ce16ec1d183032c2e240c48580b302fe5d32059c117003a0054ae9832b2c2e148c416805f0252239c1d184891216240c2508101020e06042a48547016653940ed41818ef62362094c5231216240c09491f9020e15243bd8d2480cf487c0e991f680bf017c00a95d30a460074195882d0942585c03383151d2204140bfc7c70f82148c0d981330a9205fc0c085bb243e074e3408225041e194482b92ab241506060c0807f03b505fe291817e8367453c8ad9153044a16ec0c0417fa3ee16ec094d1f9229e15240994067803a0054ae9832b0a46239c2508117090a04a4158830703d6259c8fb85190b76019a02fc01d002a574c19584a10a4620b4b0b88e7022e0acc8fb85bb074647bc8fc848904b61d441c382890de9007608b801d07b6007408b80152ba624cc02f9617125e148c1068e910f864eac0e9801d022e0054ae9893300be585c4978523041a05fc47388cb04fe06ca106c77b1a5505fe08b801d002a574c499805f2c2e24bc74887c3275605fc0e9c5a1126250c40d9c77b1abd05fe1388117003a0054ae9893300be148c47384a112f60e8ca0b882d09121904a1f853b0cba319a08bc25d03a600544d5801d0a46096408b82c902fd045e00e8015135609741069617022e074c124852304b23a443e193ab2a2206cc4c8824e8593007400a89ab04ba0834b0b811703a6092443a824e84bb074c00a820d2c2e0e2c4d5801d0942245c4ac83bd09e6239cb8193b91a2e09745b78ae3194a09fe43a8c3284bb09fc1ad825c84ff09fc5698c4f11162f2a13fc1eb053a49f41008d4e84bb2e2c5b184db05e109663c18d28849f1e0c6ae42498f062cea106c1d3002a56bc10680151356007459541d3aba600520bfc7831915045e3c18bba802b1e1c00a827e82230cdcb4940f5ad0a5792033c54923f100ae184967a802b22f400a964b00cd005600e8015122200ac00e801500ce0cac44685e70532239c35183710d0a1e1c07a8b0b1a6a214c6bd40f595722f545e38bfb17d208f429b856a80cf00741ea402b803a0054488878700ce0d6c015801d1afa179c14c86a306e21a1407a825d0222069408b8b6b193e32bc4af8c2d0562042c38687c30f8e1f3440087ef11620b341278464822f06945c78d3518b2)) (q (ReplayFast.packedGroup 6 0xb362c888e31fb615f4b0142c9810a022c07180e10c1224a2153cd1b02122eda0e3c1c709c50a8607093a0800f012c00341dd8f0a04740ee85b507221dd46f7863d111a0f9c09081e30d761074a88948d293a233c0c6800701260cec1d188030e8610a44ed88b50541077615388cb03b90a9e35d86b50fd2489c152815285431d6415087768243574c09082a6857b4e2436a938684a3574c10f4121824216d41c88fe9127a107443287b8824309440f186bb057a11ccae9948d02924e840688929083a04840d087d91bde1d1c2144121a7420344193870f0242046c10f42bdaba60a9e35d825102710a2e245874084a3159415e82c9059a094404583cd2b6a3b9435d81e305e20a9c1f886b508820a2ca8a95a32cba1cec212428b85164c2489a83f301c24c4a220d30325721a741008d548517101c1fa930725764c3c0708281226d094615e82c9059a0bc4153825103c60a2ca05942307c70f8cbc1908887c71744207840325f10b361f1897105990a2e0f182bd05e20a9c14582c904a256d42fd9417282257121f8c4fd0aca0fc2214d6d708524c2420c930a8853100c202931a857b0af427e85650d760af40f183f1a7420344a468149125256d423983910b5e56c43ba8ed90b96176c1e5847b09d90af61f8805105e216bc35d82bd0852053ca1b88110d260a940bf932c88530af41f8825100a20bc4ada81e30d76204435a828b07d21594349817f273e4e249ce840307ea434c71f937487e30af412895b50b5e078c35d8e3107e20e449d0948d08e603440a4892900aa15943ba8def1db218f42ed80d50cbe173a1f8c05110910e161c2800283c7078c12743b58d6a0ed491343ef892215c473542dd84a216bc2c982dd0236109448c428b8c9a078e145805191e20fc417e951100a10356941866a80a356f41f881cd1c72396c06881e32d9604cc06a9423098a037c070959700a103561f881cd2b6a396c06881e301aa0bc41f783cb2ace010c2ec93f90e590fbe35d869307e238e472d80d103c65b2c09983ef098a153c3ad80df01c21d4c431805087df0fc471c96cb026656d435d888d0d6a396c59f83ef0a22131407084ed076a09cc8bc86d923190fc672d80d5167e0bc4ada85af0d760fc4a16894d2dd23b6431e85cd0bb623c436095b1110607dc32f84290aca0c7c3ae4429831a024c39643f1ad960bc436081cd12da54443bc8dcf176236f464188db1a390bc60e695b519a21de41b7951112da5b2cada82f10d820fc4214888d16de30ccb138c9888532dd461c962719390fc6667888d19910bc6ada896d06de544436d82f1000625dc66c85f1192d0e1624f88a886df1e14ada8cac85e30bc4ada877919b10bc617895b511e232ea178c36f038a25b4178436f86de56d42d795b119a10dbe22b83f10d7652340a493a101a224a438784592b6a12ec1dc86770aca50d476c85db0cce0f2c9ac844126d50af62b282c8814f15943ae402b8a5a2012013cb61020a009c0e9802b179e029c15e858f2bfa324c1c285a92b56322c09f9754857b2d840e9802700563214b4587c70fde10a462940a78a4e153c2ac882b191500ae5b0802b2bd2149c2a785591796029c5e4402bac1a2d8415e8163026631ec082946500560dba214c2b10612275a1b7c163189a14e48ae854f02b6124c627402783a6009c29395e9039a321429c842918d500ae386802a804f058c5b08815104e009c1b7852318b120ae0538c848a47396c59f85610a9e16bc471846d01a20634a3b972c86df1564082831322aa200c3a791650e1a1df46434027904e20542918b61020a0af41b788cb07461d8c1e4853110061d4410088d1004e45b2413c815057a058c099855903a50dbe29482bd06dd20565b08105057a058c8ae8133039a2d84082915d0a460af440a852906df0dbc45b80c6902b0af40b1813303ce232c1d183c9042a44fc32e803f2d0652b2137c0dd04dd201e2d48385296e072a402c313021224523e7d2ab10aa507a3d4c67718dd1e062ec8e548dc31b6c61b867d19991b6e33c8677185d05c60fe903902e24502358d4010d611b3e09f814117e5180e7528dff02ca3b3a2c5c30905621c34ae34589a46e41742a1c17122c114fe15881052d5d14660df848d06120832279c0310641132e30786150ded130624a82010e3d126e36d87890d9e1b849cf447f896e58dc3d4832f04cd0b4607184b701160214b1b87a9065e0b44135445d8f021e2424d4439865e51421d2c18909950ade185872284ab14643be84f283bf1cbc3898f47056e1d54196849882db030c34584a108fd00ce21c804307a1002e019926d0f9e002a019c00b244e08cc113823120be47fc91c8195145d002e9139267001649b411982270462417c8ff9239008228bc1d2886f03be55140b192770002458c8d184f7098214fc9fe885724aa5104200885c80171174005927124ce489c03f8225045e05b412a91ff2472491c30895d1081e180c2a19162801718ec9338c630b161aecaa1800b27fa417c923858900651f3e3a89227247208bc22ed54320bd05b60b694ff23450956913860f20be499c31d865f0016558c2c590e924e2095422e840327fa495222ed5e90942205422e400ba0be489c077800b100900ce82f803324be489c3e780ef24e205dc402c22523fd1fe61188217045e490c904954320a5) (q (ReplayFast.packedGroup 6 0xa1c0f188f31b5505e605687c30fea30240bc8da706fe34fa0bcc24f0f8e21140568c0911e6570460340ad9a7e093c2d5802703262e641ac87c70fde1f04ae9854f135602b40018105061214fc37d81e90e0e0be417e8389167e396cad6813b07c205e49f1807f297e067c1608a0685fb302c3bc8c0c85f31f1c3f7819317320d6429f8309020a0ac43e087c30fea04f41be82f9042605e2146d3ab06cd02b617e824e80b3574c58b4027804e34fc12786bb0f864eac05680590ab25762056cd3f0562574c0c98b99051a4f5202cc24f1b3601640568c071d7a36a2013c193173234fc15895d308ae000c18493d52ba6115c001824f0f861fd4013894d135226ac3908829086207346024431997a10c46d44027aba6115c00186bb0f864eac0c98b99093636b48928c072a2221d4013449baba6115c001824f0f864eac0e68367980a44946d3428783c636c20c9c49b050e093c23695e72b2a0d9cad385cb0746064cade85590ea216e4a0b884a850f0a1c127449b82ea359a194c6d90da2488a143c2870ef2369a143c175075a359a0bac7850efa369c12795c102ea174c24d85fb049e0ca469f84a92c760b5c5cc83550c122c5c2fd830d06a60e6465e8da9101a205c3f387f5050e301a304c5ad0a9e12ec28f46038d061a8c37941758efa369c127849b2c76180c2fd85ad05ae23f45cc83551a7e0a8c56e8cbd0c8e05d464a8cbf0a9e202a28fc7350cfe147a301c24f095236922fdc24f0ba626a424d45d38efa369a003c0bf0e32189c003826884e70404aca827282f714b4083817b2a1d07f669f815b2cd105d60a0830d103505960b2800282e307f40ba81708ba345448a091091cfe458a2e7c30f19d116662be85c68a6b0c5c18a85468217005429a859502161be22b1c02928e9155e09e81be89371e146d2445d879e35dc1e643b58f12126c36e86d726490a2e10081be84c72894b4d81fb04c63dc4191845d09360a2c1da426384c65a543d54523ad164f24232451b841a07ac0e9426f894a09ba288c78f0b6d02761b5849700e606a4062875f291a4e841c88071286a063477c809c8a031c7c27ec77d0e2d107e1aa835f0a510316062811c80e3523403893a0826b04d4394441d883a2192122c0ff083e0f7406c859901da039419f8331048a1284769449186ae0a4222cc0a1069511367a383d2883709c415194171ed90ece29796cb16c10ec60b181af020a14021d2c0270b410de6099815b2282005600a820c84770df40d288010476567a149c09107d60ec20b4c1e501c902f604283a4811b13f428d85110a4642ca031d5d307660e1c1d08331074656d44788063011a02f424f84a9000605a4a3781650e9215644a68859079505a61e783cd0c32207205ec38707420cc41d188f10b961d243a88559129a03bc02494af07a21bdc42c408d808622e2031c3a311e20ecc1c383a1065e0ef4af093e52b6a023425495e913f607d43a487510e9e15640ad859b0dea1bdc354806300060a4c21780bd25563cfc0b4849108120ff48ec41698836048e09f814117dd018e47188c900c502361c383a1066257840468591093e238c3d994d10f021ac47a0408d87460ecc1c383a1066256d4001808d10b226acac4815b0e9205941bc93ac811b57841c3869300060e8c47883b307420cc41de93e52b6a07dc091854f0ea215640ad859b052602349d680dd12c20f243268459092205a42268d4687932654640408d811a0f24236842e87931b7c36c938526e20fe4867429382b609cc89691408247048caf08387077a07dc00188f107660e8419895b50b9625840b2815b0b5656b42b98039052655ec50343b3870e0e8419883bd074657849f295b50266163cad5815b11e215642cd95d92bd257f42e5849f00061a4c42c88912eda1d344b084ed225a5bd21c1c6cb0dc61b5c36e9227244a328491143798b9603840b2437587aa21b2137c5630aae024413780ec83eb07d4a34804101dd0d7633389750d71044e1ae85d28153044c0548b7886bb0ecc02693ae854f346c08282a686234cc499d83f9212d0b2e18683130e510a0e141849507061222141c37906ea11f20eec0c70a5103361ad870d02120b2a003c00707b1008e0118785023900de18885948047008c01b80cd11aa074a01bc5f103ba0a941c485b5293a523420e96cb2a22574c6f783a3006e008c3bb87350b4214c45b08105283256fa0eec41d004654443b14023ad96008c18340cd82a61aec35a87f1037e0a941e487e32585008e0df867904960d8435d85cf02a617349d080cd05061f84452961506ba1d9c052874103ba008c2f881db0e1a0832141c7e70505173e20e85cd8ef204a22abc091094a03ba22cc64d08b1148e28d83fd218d146e27e851108260fec85a4511882e105442144fd91424ddc20c840326f1138e936905f298a495213fc49f04fd10ae2159514898b19dc6b744bb8ae654fa216c42d15fa2bb2220c5590ac2511c43c83d0885f110430e842f0aad124e73186028923479c8f283f323bd05a6226813d18210596453816902ca05cc8ce4169a0b205a481c447b8402175a239c5ab033f146c2b995ac826f502caae801b001e067c0cc831d026d1166245895a88831874220840b07e642d2220d0a707fe4d5a1f8c787092a0e042de433b92de204465b4327884a5472178c57510e1) (ReplayFast.packedGroup 6 0x251c27985712a19096e00f81b2826b02140488189032a063c18e8ee52a5a096c17282c5026a46ac179805309f90bce946877f09ea435ca39928a858b0b9417985a10ec608048db92bf22da49f416292c50e864b1c06384f700a61a1a179c2f703d6258c179948d00a617541d7854a85ef4a348d5927d05ee4a543a3928f0efa0d543ea928b00a61ccc1f6425b8e3e14a424a825b07ad009e207802687571934013439f8822009a1cac40d004d0e36205802687131024013437f882a009a1bbc533004d0dbe295802686cf101401343598806009a1aac401004d0d3e1ff802686970ff4013432587f6009a189c3f9004d0c461fb802686130fd401342fd87e6009a17cc419004d0b7620b802685ab104c01340f586b203d215fc1a3057d0b06b6581b285330db422940d5aae603520abc36b02ad0a4e08782dc80630e54018405d9c120172146c36f00450a1e37284268423145428140338c1e00ca028c051004503361ea88be80f7006c266405f804e0f8ca11842880a70a340294059880e009a029d64b0422016406681490aaa0b0439a807b11ce014c2f3829900be1d4c1968339052659d434486e729fa07b2066c8250291016602c888d0bae0a1c3bd82c10baa0c4c1aa82110292223416085d50562209447386fd0bd20424066858b108e009a02cc15304220a1c160814911ce000c1068059037d084616089ab05aa155480d87af04220b9417c876312c607ac41a85550e6a052403d805305261d4c431887e85f3084416a855520361cd40a4807b00a61d6c3a9829310c65712108c9ab111a0b0438f85bd092a14a42a3841f034a084216ac2c113560c843d782d506461f6441a81e9026a096c0a98f6d040257dc1038ee51fde4bcc3c086bd0c490b5616085b10e6a01ec10385e705321a8c19b890f0cba195c02784b50be61d2c28f42c18b6226aca66828d05820c0c16a807b2c822094446880b0bce0a643a885530d321a8c1968339009e0be420f811d07e20a1217cd5cd012a1a32142c2e5073220343f381bf02a60a140e942e585520a8c3b142d5851a0522160c28d0582154c405814880431bb4010813085970c3408e42c185320cb419b85e7051a533439a82c10eaa052403d884c858318d4b9b804f0d46197a146c54f05aa1cd4ad6847311e24edc311428793560472139c539004d097639885fe8293052419142558ab217042df956c849f08fc1b283870695092e337858c848b4f5c060800284875044b9c8fff09a61c741e787a50d6d09060bd95870de90686451829482bf06840af800281fb03e407e822882cb59bc0b2422983320592101d25f0d9a487a0fec0130036024a046c08d004d036e489813f08690086010801b01b507b612e844b004d02a615382ad0151078e2458026839b0014a08956708de504a0e4c7972329071e0ad87bd2395067e30a944682931e1408e85cd0be2574c01181490b2a26ac3de815b2dd21ddc155867903d647320a4c20d2ba626ac1c593e50046052435787bd02b6067ca0f801b001e04bcb7480232a56071c41181c9026a07ac4458b608393450c8d5810505562d820e3c7d30a5e0aac8d5419faba626ac011814902b61ef41c593e52dd2067c3e9852f0cca0aac08291ab2b32451a0cfc31510460c1c748888b10621f0c19293ab2d7207241d581348293574c4d5838b27ca008c3de815b277205243b0873909be208c4454149854a0a2c8db40a982c602a2075c105020e310a06cc4a901821c2ca3280ef007e0b32046c311212a424c1ff932e8103020401340378a6a00dc2dd406b88920234013402589960f4200fc8cb2b6a008c191801f029203ac122401fab6a008c1918149004a007c06c89651df20634035838d01b256d4011832312ca007c0a481ed01d64ec42bf8571035208d41b58ea91cbe06c41a58983048201e449f80ed03271ba425381698cb2009a035c8e1130601aa0a4c14901b24e84ada8193029b16ec3be85368293007c4b295b501b20f740a4814d02d2087a0c9d5b5023a007c4b28163031a56d401180eb01b24e84191838d05961df42a083b104aa237c1f78485018e092c33e88e904061a5422896f681d756d40c9838d01b24ec42b8801f12ca008c191832101d608d47548e5f0362260c03c893f01da1ba42538027137615a4276406b92ca01ac1ee801f2b6a008c1918093094e0e3406c819303da226c0118323004a03641c693b101da15c4af7806b036203ae011832301b20e34ae58331032606340f68ef9004a4ec4470857b1306551425380eb110e17e404481770e260b94382419380460c8c06c838d2cb60f744b280e5029205340f2821f063a09120bdc445085e009a0bcc4ed004d05d697480ad8772009a02cc2b106ee0c4c1a781c6804f05d46b395bd1a02016401381931d222e62013c059049e009c3e388450f864eacae98193173202b40bc819f17be0d841c48b3f039a04ec13981331a0605ec40d950906061d941cf854306ca587c114914e833f02b418d86c109de574c5f581fc815b009c0cf8d050d8202b20cfc1e3033e34fa0f1c9ab049e153c01385791a11067e4d586c1051a1f0a056d5d31a0a0c6c89681fc804f1f0c9d580ad004e36840bccebd1a7d009e12780ad2ba6064c5cc802700062c6c55d85910b5e07342e382431631009e12780ad004e1f1c4228179039a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5a29bca230592124625384a502910b26922926b0622494a15ac3eb0bb2545403780412b1a07ec04982b50aa2098c16443b58de20ed419144498a6e1124248835526b114de9b5939906224e02299d02d062643fa295d2450612494a170c2e1247d0e161c292fa8a530cb4ae1451fa73a4e2418493748a374c04986830926391006200802706b248f228ad23320a2009c91644d5a61e4c0c184931e884f4ba4975830925d90d461a89362875b109c9844385a10e0c4c9834351a6f60c4c86042e1a0ae0c4c92642d78c0a0dec7b842a9a0a60d3c91e410982120bf41a790a882134d641c690b681b304243bc80d8821304246ea4241a442487c192921c81b3042406c877d1ba9036615481631ba635f4b0680d928ca10ccaf48593221a0e8cade87510b7252b4120413d97fa04f469c42898dea0a240bd42a985c20aa2120c4a9048203b2154cb3b0006583406c410982120eb43c28d7c82130eb416b85931cd6363c64581091a3608d46dd86930cfa0aa49124109875a0b5c6c785931cd6322c1a895c129a225746ef8385093e35740848dbb0cfa162a1e3c89109aa17641e3801928091086932905d05f2009c1ac926b248a10849294513a0a60e2482d4503a06a0d2c81844fda2b6457c16e902e89f713f427d838d0712426a27ed331212e0e7c9a244fba1260b7499a44f7871a490a27ad1e7071a477a0d8c593036113b627690c889df1d4436444ed869e4e021e1c5d90cb60f0a218c49f0e16030421844df82f25354269440988124df4861831326c913669b6935b06b242aa269c4d309b20d541b390c889b342dc17c938089a7433c9cc83592709133682e92450626494a25dc4bb219242a41ca90ce897712ec9b582f926e112ee1cf8027273112de33c87a8896756ec6dd445988b2163224dc49b216e432418490a88937126c9b5835926b1126e01383132701043e08788b2892311249b842b389e20194159440988124d741a790ac88130e34204448ba0be49541ac83670626499c93692470ab25cd21e3c5db078e11520f1c1e31add05fe0bf8c610cf219f46dd440b8816415a075c0eb16c111fe82c835520a9104682d841120b111c6ab984f101dd1106220847124860bf4928447187120d2c91e40cd817e20cc06644618d8e02b42db445785ca125414e852888a7014c10f416d924205b21d5c3ab244511462a68655051213ea226c7470e9a195c2f9808288974d149988311267511261ca8309270911162ab81b28883493491f831124b50ea6001848d086a586c24684350d7657641d483a2886b10bc3bc8b2e886316442e482f10b963f6c3f9804d07dd10be5988385091905b60b689690b2e1284226968688534c443b2930c87230e44011832301e6165c25085dd07a5109e844831325f904d61ac83092105031e09a80c706220e549844419865a52d220bc51b23dd0b061608306882b1df423e4413885a2bf42e74411872a414a207c7b7065a4fba206c661047e1242200d0550612414a04dc09b0801102e92d839f247d102685d82fd2185101e01e80410871100e2018d7a880b1224392871e880702b46b7440188e211521ffc6ed079d0ff62d5941287f71554289426f801e0f42121c26f04850fe6a8a890901d90fde3bc8bf487eb164424f87f30902185422043f38e9612621afc201010240ea167c35f03d60c54084870d059e23ca140c28107e609f413c91c287e7443c13d9112850346dc8e7828122210fbe2ac85612c010fb68e0876523890f8e1b08767114a22bc9d5879f1c42305c42786d287c309cc04087b487bb01ac26c817a87730d841af8b60828b1bf435686d3028a1cfa1d8c11d061606fa1a9c3f10b6e1c8c27085e90cf605162d38144863f5bbc8d242f7902e1dfa179c761102e136a0a2c1451f6607ba15cc69b0efa1b1a10ac77d0a6e0c5c1a9418f8fda555439541038a5216dc081849483130ce4b4e835682730c7c02a40bd8c46575a02ac055031e02f409c874d103a00ca09cc19500aa172c04880bd008601540ca818f010a04e407184f1079e504413585d90b0612cc494821527f250fa05ec2f3057202f40c48195031e544c3a684e9063a1d1c48680311b0a2e4c2308cfa85e70ae404881952a2a0b46162925124c60c2492142b9832a062402a8091057256b2162c2c506aa0e5491e42c5a49e0c4492042b98ae6188cad1862a8567010c1e6826b8b1e5aca131c5750b31085645182d2827301540ca962e826b4bfc98583092635031e97e835525f102f602a818f0b264e9419788b3032a038c05784bb0179015618f8263010a06240638633023a0c740188053011617dc02a8215297a1d1c39b873104d6176c30b832d026a098409c86ef0992258435c4135826a09a2135c1fb032e09a43418148842b031c0428055032a0624319811d063a00c4404805301160244a6295a307d659642ec82c903f6085479f826905aa016413594d511ce04e2135d2d525fe083c9514263832a02140c480c70c66047418e80311012022c048818f05a2098ca6286b30bb207eca1f4263831e031c319811d063a00c40c49637067e0cdc19782d1096e0654042880900a6022c04894bd0a3a1cdc15996872d3607ec3d9888104d6216406e826285670ae423f8135812a0522063c11d063a04d40c7952d02921df416285410566031a162c0532c82) (ReplayFast.packedGroup 6 0x1ba49e6829501be0d5a015c4a92ba600ac08e4039847e17d4148402b8952574c40c802b0a020c2c07a9218805712a425084a7037a08bc1128233036200e4015831d01f6063c9164039895212840de95d310321cf401c831d09e506f625495d310320e5c82880f5863a0672015c23f0dd600ac3384039aba61404185877d0aaa0c1c2538225046606c428a831d069a055c25782b101ea0404274819909ca1d342b88039002d06c611f84a728221ffc8fd832d0ce1067617f811c83271ef40ad831e8323056c3de9199233e0c448cb418f8efa051a0bac47d13ca1ce20b6c50110e6055e2a0877d0a8d051e34d80ad0909051607181bc81a7041470e87c5101e09b41518414816b0a0c3be847d0d360a8c10a402b865a5a6200ac053002a00ac04a84a1094e05149d49739031602d4293868f023a034c17289470d56091c2b740d38a4e109c29f8628816b014c00a80950942129c0c5802b028a5ce49d480d3023a039c03b802b028a4ea40a38053012a12842539739002a04743c380d302ae107c0708191128a02d415b40d3805605149d4811d02da055c0a38053002a025425084a7031600ac0a2973902ea1aac1c780d32c82336c2bd87452e4624a40b4418b87ce541cb38894082db055c0158145028e025425384a12e7200540c5850f02da039c0ba8cdb0e8a05a20bac1db03a6054c3a0829f02e905b6015814527520472073c39701ce1884189904e82af00ac0a293a9023a48cc1cb9220828f00ac04a84a709420514b9c93a900a601dc2b487bd02b647248ea91dd072e11820a2c095094e1284015805300ee0c7430387bd000615a406881170102411208bc27306ee1cfa068c4f12a2a46648ce8309232d02560158015022e02540ef86f30dee1a9c1d34095812a005406883b90606045c03b814507e20bb408e86990509051608b894881a3045c4a495af0056014c03b831d0c0e034208bc117005600540a393c703be049c0a283d30d4e249a0a2c19d2506005420f805300ee04743c382e506a6051405683b125d1051e01585f100ee014c0ad87bd0392045e015801500a601dc181831d0636181c24687bd083e045c183805f23260b94093c9470cd2208208bc02b00ee014c303831b063a19cc02b836b022e03441c794971041034603b801500a61ef406841178056005418d831d00a601dc3de8607067e251c068c457232502562f8802b812a56bc08e80770366076c029802b002a0342073c62925d503460d2845101a2039c343877f0a9605f426d40e7895a0dbc08b80e703a5045e250970305ca105a068c95903a6045c3bf854b060a034208bc4ad06de039e3a0820d015a039a068c77f0a9619ec158848e8057005404a95af00a601dc246811d03b600ac2978681059e1752015c20d00561a1204ac05300ee025424687bd06f102560298250802b01dc0298f91012a123400a815307e21ef40d9882303964eac40683c10239005604a848d1f2201dc029815b0f7a0e2cad783bd0b3a5bfc1838133002a081c8a393f30432451204ac095060e0d84ae9805300ee3e440b683f1043e0c741a9819d01aa02d408e40c98c0602e630f8690816b05140568620812b014c05f8e6b0c66247c2b880ef01ca129c48480d503261dd43b783570e5e1ccc04a4077a74203446f7948d042250d435185b503521d7c0038391129d01c641982e480bf1b1c38f887b0ce9007622c824a800f001c11a801d000e5b2c1e280370192063c0ec405d8b2a07ac3bb401d800e127c0608d4500ba0f1438580ef065a1a5c01f8204800f007400385af0b260a4c45993a5017202bc0a38116800f001c0c7801d003e02d407f8f0700be48940e9867d0b3e13840be872280bf008c191961f23de0f64079841d09fd007600e805f06d6001c05a807100460c8c0c7801f0006505c9028077024e4e843be87d4824f034406e815680ef481482780810426005c25391ef1e5e03ba02fc01d06d6000c2d79591049a045409381b100e6579c2128327293a03649de8077066e03b4252837700be087416d8795227d087683e84991e5e1d2c10e405f803a09340938115084a01cc19393bd01da12942d781b1293a0cdc03b807906d6579c72f805f0a860fcca014183862e104a00ec01d00065b2c14681830a6a076224bc75102d1063e00f818e851b007405f801f0306063e17280b4830702fca34801f2d96164c0c18321031d007600196cb003e00740038535016a0b940ecc3212431007600185af0b2656444598919065a0344102803f01de129400e8081209d0076af388b30b2616bc48c80d12b220cb4102803f01de12a4349801d132a22cc2c985af12320344ac8832d040a00fc07784a92bce5b2c64082a50519060e06e80e303b254740c193a486a3164c19e8335040a4e92084c10906a1106e84190850622422a04ed2eb21020d9c97740719a8a007c1728071013a03fcb7c91ef07b31df423a81eb0a810276b658003013a5be4190877d08ea4b8c2a040b5ad960472003c0c9016a000c0118323092e007c05a80bf07b25c4cb6580070b72505c19085350202140420d86c70a8e1304386835b0b164b4433987a688371df420d847c8a87164c2d796cb06420b6c43f87510b8d14fe1ac83550612413c9118e3f243514de10b8223250910fe29b86e9029214dc21f86e90a7318d432f957b02de)) (q (ReplayFast.packedGroup 6 0x34c2808007060e0d841818055003e1df405a847d0e360a8c0f7880f10261f143ef8e1d1d06040405284e901d258cc90240e980460c8c005801f01d201fc7728239257e4af489885df05aa108c95d402b8056007c0118323001603cc07d81be82070dcc23e40fb80aa554c08e81c506e606ba079d3e71dca01aa015c01f00aa554c01183232aaa1974015879703a2023c079836f0c0103ce02a95530f2e01dc47682b881a7007c3ea877d098100ae069802b2465034e0118323001648c2015c02306461974192837f00b24144011832300aa1974328802b065620f409682fb265d00ae32483eb0055023e00f86750efe0dcc26d407780aa008c19180771cbe0c1c1b083bf0016007c38d81c112fa014c07983911bde023c0b784cb0dee05ec3cb845728ae040c3c18399101e1f1470e81010f1a13a203dd515245d015607d807b2a22007c0118323001625f414187af11ce000c02a8007060e0d840d180d3092a1c7c2a384892d760ac413b95ed27aa19d409786c70a92406a069c2a301a6258a097c07b01f6544419087af00460c8c4738003000e0c1c4cb81e902d901ee07d800700460c8c00f95d3043e5974b2d85b3029e58cc19683390aaa097418c801701ba062202ac0fb000e008c191801f00f6574c10f965d0f5e596c2d9814f243258cc196833900aa155400b825d063101ee011832301f6239c00383070016007c00195110f5e0c844be828302ae04142619175098201ec83940fb80460c8c005801f01f6115c094c1f5082d03eeae980230646002c0fa801f12f6505c00383a3060604a407d8963287e0a7432e940b0ea2090207dc00701f60c1a094c3a50eed03ee00f864103d61ce4439875881ef5c0c8f74089811212c428640f5abc65a5437b40ab88ca1b4a04ec0f7025e012c022843880e305041fb86ce807f35acb79945c806f12b4296845e806707e4494402ba67a00cc9974015809203ba005c0f5095200dc06284a9006e047425084a9007e00ac183800b00e2005439c8723060214c2038c4a9036600dc01f800b11f5005625080fb00060c34254803f060e00ac01b87830016107c00a807103690056254803f060e00ac01b87830016107c00a81b700e31f1440782e50731005625480150e36128407d8003094e002c029818b007e00ac18380a5015650d415080f30dd21b9c038809d08524244401817306ce4c6a055c52f015617a207ac4a1095200fc18380370016071407a837d018a00ac02980fb10461ef40ad81cb23261f443e28e8305ca144207dc03f006e12a40d8403f806e12a408e84a9007e03ec015815281f71df42548128807f1df401b84a90942002c253803f03a6083414f8f0702fa06fa01fce5f137600540a381dd053e486a01bc03f006e12a407d81a52b7a064207dc2c1034606cc3608190807f128401f80fb095203d40ce81af84b6054a0cec9d502a604641cd8307111608320c9c6bb076614bc0d786c1074903eeae980fa832306fc017820c81f712a401581530952002c0e984a92b5e0c1c250800301f60e0400583b9047a17c40c882bf041906460d1859f2d761c8a07dc38b077a128400184a90366014c253859d07ce56bc254801500161aec6f7943505424e841d183a50e861ba437380df0e92079c269876504ad03d625481be807f574c00140378952002c0e9402b928e00ac1c78596805700ac254801f006e091c01f406d81c20a3a01fc01500a605540c940378952091c4a9801480571aac1c784a9002a002c25089750bd61dd42bd8571006e091c3b986130c2a13ac4a9802a806f0e3c3558f408057129c250959b071e1aac00584a92dce062c375801f0321002e005803701f63e44015400b806e06f407d823f01ea12a407080e3052e002caa4819c801700fc07d80e1094e08fc14b84a900da1b9ca0f86450002002c3b58128806f03ec01f84a7006e03840718a2f2d6a103a01bc4a10006129c01f93fd006e05a408bd411022d00de25480f503920da401b832d0942000c07d84a7007e4ff437586e927de037c1349411080202040ecd0510ea241620e4c0f5095206f42508003060e03ec11f84a7007e4ff40ff87ff02d2192437593c32d324e9c05281e90f2e3a0c3e480810fbe08da0dec0fb047e129c01f93fd09420db433188ad10321ffc3758a2f02d10516118925081f7129c25080fb007d045e040904b20b6089c82740fba7fa5554a0b82071dca003c2ec83cf02d103d601f84a1094e4ff4af09555282e3b943ee800f29aa05a201fc03f2b7a00fc1b280fb01c603360c483a081271ce44b1847d2a2215b43b0403f895200fc04980cd08a60672066c0fb012612a401b80e101ea0c8490c9207223609e40a94093895203ec07180e101ea03140a9883308861b9c35186a706ae3d1c027403f81f6038ca6b80e101ea12a425084a706da051400386332e2639ac01f853d0006024c00a85730ae201bc14c8f7d0b86033408b85690379033673585710ae6533429283930e6e03320dec0150a3a054c89a86e9290a0b7a07dc4a9037a0a2c25080fb0006129c040904c837b03d4254815281f703d425495d301f606f40d884a901ea03ecae98415092906f6ae984952e26005420a40fb8952574c07d811c836300540e08452831f070400a40fb895206fc10082a3240903d607a80e101c6103207ac0170dd6) (q (ReplayFast.packedGroup 6 0x180c26480f10e2a02e2003c02b018a00bc015802308ae002c0038769012a014c0e0871b0f7a056c3cb842f083e471ca58803523de00ec81e8ee5236e1304179847b04020bda01dc007010208b432e81c6806b002c724962928ae1a9401d8751051100be015802308ae002c094402b801600ac04a802f07160ef42ce95af0ebe574c005860311ce0d94264815501e2013ca128b9d090612c419f809d0ae2092427587e50ffd00be01595af060e0d841c583bd000e1e742ce8023040e574c029815b0f7a1da421796ff005e175c3b085d503260964082823d058d00be411802f12c6152c2d0805f0e5100be418888b07021ce2015d5bd00561534ae9800b0de61bd401a8041010200bc3398023000e00fc2e1869102560c1c1b0809300b6175c2ea81050b1602fc08896a280b70bd42a087290b520c3c10084372dfa02fc1579692807f008c0a9800b00561bd432b81f7007e0a7420b403f801600ac37a80070f16574c3798035008200fc0d2854d010200bc32484750b420d6c18a853104020ac402d87f70ff61ff43c987df0fae08e413a81ce8083008c005875900061a2c4928777299a0a7402e80f6805f00d4005802b0dea1bccae9800700821dec00181a50d162494a66802e8083002c015803502761bcc339854d000e155c2eb95bd0baa0d6c01f88e70b861a440958307096a04142c580bf0a921c44311959c807f001c2ea80230ec2002c01586f50cae07dc3208192806b00fc01580352ba61234034813f007e01a4020871680d3001c2eb404180561534ae9848d010200d41bb96ff100d00fe015854d2ba6123401a837700161bd401180070f96056c01f847d0e4a0e8c3a3875123d500fe005802b0dea008caaa80072ba6056c3e5854d091a00d41bb830f040246e43a891be806b574c246800b0dea1534011800709b61ef40ad95550efe0d7c1408201061e544c03491bd237246eca5695a52b7a1d343a883250fb6152a015d5d30046001c34c803f091a1ef41d18303063600ac2e1830701261e2c02080350d02152c2b6877e806b001c2d280350bae20c43944035840200d2020c007090e15042d18830806b513cb6e402b804657dc005802b0d320e8c18d8041004657dc00395d3007e056c3de86e52b2e1d341f694b1006a01cc10791b2806b1a641d1831b2ba600fc246803527ca0dc4011800702b61d343de95f70dca0fb43ea830303261d8c29881f30b42168c3b64073804619f4129872307ae138201fc69900e656f401f802306ba00fc37280232bee01dc0a1969b280501deae980030b860c1c1b0803f02561b9418180770ea615242a983e1017d01de2e1830706c200fc1b286890ce61b9400587070ece22bc3cf81b7014a01dcb6f822b019a0f7203bc023290500fe34c95d300161bdc32b865100e6000cade803f006a0d943d1833f067219b437f839d032e399c0274035ab2e00d201fc00b0dee19442fc95d30046001c1d188810ea21acc290946f007e551405787ad01d901ceade8041ac2e574c011882d11ce00d43ac85950c821dda01ac307004600d40c984750a6215b42d04035860e00d44b187290fd601ca01ac0070c8207ac0ba8760805f008c3ac853b0b2a00bc3bb40238082008c005803512920312020c00b006a25240628041006a002c37b86f30746569c197844c8083058c00580351292001c06287bd0736046410685f9060e0c54040968e806b002c3398127018a574c1cd8119060e0d84246820d006a0414af28707295100d60058127018a574c020848d000e056c3de8119060e0e6c106831509465a3c29380350b360dfc1ac91e2806b01dc020800b024e031433980570cba15343298089078600d43a983d50d2a020c380824e80ef002c09380c52ba60e6c28c80aa8083002c09380c502320c1c1cd95d30ce6023c020874d0dea00d435480768083023c181800b024e03141c3867300ae02ac020846b0dea0cfc19886570ca21d1cb4983748083023c18180ab0a92002c09380c502320c1cae986670dca1d4c0cb85fd0996000c27481ed020201fc02093f2817f0314ae980070da6305c37c869b0ada15aa055c00b024e03141cd95d30232042c18386731c3a1f0c3e693ab116202fc03980ab0016049c062839b2ba6046408583071c3a1f0c9d586730f9a22c405f807306c20e1c00382b10b1608ec60b40bf8b2a119437c408f8016049c1d180c480ef001c383815507c61be4291859480e7001c2a08729224a175202fc29d075d015605f863301dd0106003844480571bdc00b9457287d008eae9848c800f01543608041000e00ac03b80230646007c3a88651040e034a020c041000f001c2af802a8083001c015855d00460c8c005801f0dea1bdcafb943f002e01040bb891c800f00ac02a8007011e017c183807301fe15a2047c05500460c8cade802b00ee007c3a88651040e023c069c79701a6481a047c023064600ac3a28001003e1944103807700aa56f43a888f5011e1014280877d020502d600a973480bf017c02a88f5000e008c191800b07f2110400a802480bf123402a95bd00be0b2c0df405f800e0d8402a95bd00ee05341f081da800f0154ade802b0ace1e5c003830706c200ac2b3855300aa56f405a805f0b7502d603b801f016900ae02a802b0d8203a200ac043002900ae015831d00a903a608e80770056) (ReplayFast.packedGroup 6 0x3a40a580b70f42079409480f701a612ec0bf811b034257143704031818600cc00594050f4200c407980588097030c01980cf001250440f6800b27fa50142ec87a103f607dc023804b01ca0d5c4b5807a80b3053c0198079000e0164005806527fa50142ec87a103f607dc02380e506ae01ee01c86ec80cb4ff4a1f4031806200cca028643017900c60a880832e1e001c019808300ca01ec25d800b023e049407980312ba613146c0407b8f2201d607985e080cb00cc00380ed01de07b403a809900ca11c2035c06700b311c40f64035918205841e680fd02c500ce003803b0066057c44885d90f9e18c2019c0350066001c01d80d501fe03cc26f8013001e05843254033800e00ec01a80d5022a02bc2bd941100d6002c33982690a52037c4308049016218649e5816300664fbc0c2807d29c61d4a01ad5d3000e01ac005869309a605fc25982ad0755001e003809c806701940b14007801215f42b8803501c603840038032806b016401a813900120e8c00580a9010a024406783e9015e15c46c082ff02b60b4202cc0a9001600d409c80090746022c04880e1019e02bc0be80590cbe18ec31b8d81052a01ec221800111f233843928ca8806b04e4051803500b318340b78756806b02440428009019e0fa4054808b0146449c005817d281e029c09c83a301c6038432f863b015e0a54156833b0af601646b78de702c619dc01a8537269d029e26a86bf0a350166156833b00b235bc056867726e9028e09c80090746038c04580e1001602a404280ab015e16042bf857d018e1e84a0080a702ee41240a1958d2d36098412f80a3077505de00580a90f4201b2053c1390c26029a063c1390012022c04880a9010a033c1f48177018e0f3c30c80a682ef04e400483a301c6022c04880e1001602a404280cf07d202bc2be85710af6060c27883cf02b605dca5c93cb00620b4c327833b24da0d5415e41838db21122087cd89015a36ea003c10f000d0606245800682fb14e4003417985ae001a053c0a7000d05de159800681b3036400341758862001a0b9c3ef000d05b61fa8006817b02f4003416384d6001a0aec3fd000d056e121800682af09540034155a256001a0a9c4e7000d05361318006829311cc003414788ba001a089c113000d018e0318006828b5704003413b859a001a09ac2f1000d04be4da8006825b0dec003412b84fe001a094c433000d049ea688006823b10ec0034119ab12001a08ad5b3000d0436086800682232534003410b8f76001a082c96d000d040eb08800681ff38c400340fbac1e001a07bd3d7000d03d6ad6800681e756ac00340f1ab62001a075c46d000d03a6af3800681a722cc00340cf8b56001a066c5bf000d03262a28006818b156c00340c38aa2001a05fc54f000d02e62c78006815f16b400340ab8b5e001a054c49f000d029624e8006813b172c00340978b92001a04ac5c7000d024e2e08006811f164c00340898b22001a03fc565000d01666c482ab054a316c657835727dd00360f18d808013001ca8f81390122022c0478009245e02249194009800e023ca8f813901220164927800d0012496423882fd2481003600384a901c2038c03f8e3f001901fe00390e3223e025c927806124420b443fc853924ce09f406787b110fa217ca07926480b3001c047951f012201fc02c84a901c6024c90e90df012a0b44162923d0a72138ca07852b08c61b0c6dd4095a43a38fc0a24093812214fc1aa83090ff238fca08822323f50166003800908e201649268309247d016619280592479023ea6280070122172c00393fd056a50fa03dd23300f602261aa8309245a449c91a4083833604e40cc407786221882039c64908360d9c1cf92f880d301a497e839f211101a617c83952105019e44c800680bf1564003405b80b6017c862838921a1017e1cf838d2729016e9b990af05ba4d9a02ad26b21ca118c9214005800e00141a3857f00aa016c2b285590266017c00580e304ca238c3498003132a03ac753405f800e12a4003805b00aa15942ac805d000e04cc2bf833d11c60e8400180811bf202a4705405d8ac2001a02dc00700aa00142bf83430aca153c2ac8561137a59bc471956500060fa402e94d30102016a02ec00506861d443a582e680ab001c19e80552c7e0174b1084a9000e58fc2bb93a5022a153c02f875f098e00fc09f8ed1000e153c0ad405f8afe0cf40eb949d02b90176003875f048a000c598849d0575016e70b8e230622384a02ac0070aee070c9d28045067a1d7c6a280af01c6129425493e52aca0d44ad6803f0aca156426380030b72517409f83e91bfa3b9c1898ee2809f163426880668083060c216403f83020f6c601403b888e05e201ac2c305c61d72017c63f0057501403785c4802f0eb400b813525f1008e2009059249e0c4c9204017875a04d40139084800f05240058023000e00bc015803501de02ec0618003002e197410491270102413c826905320ae085c02c81d8802f00bc00b800b005e03bc01a802327ce135c0bd806b076a11e4a574035805e002c076402b8056031401d818f006900ee0158053018900d6003802b0016015410f402f805e001c015800b018a02540298603099203c401a87112d260cbc19b833f080e1dc407a82490c5e1d54279811c806b1324064402f800e00ac00580c5012a)))) (q (q (ReplayFast.packedGroup 6 0x1c00580192796009c019801f0bb202a4248804b007249b2025c6df0d8a4cb416c9303073e0c4484783eb261d00e6366932b264a1dac16c92ff1b7a02b46e740338d7e1b643689326804f02a402287bf004e12dc00340278bb2002c248860b0c1e007c00c93cb000e02a401383a300c60144ae9802b0ea210d40a4849b016e158c06d80d0804f006458e8006803f05bc00580192796007200cc00b003205e40b7801d8e4e001a00cc0190126008c01340198922002c7b8801f01ae02a400c942702f2006c1c780af0ebe17740228033004e0394a53833f06620d1400e8507097100ce9fe950705220d1428b401f892253bc022802d00163dc41c7801f0ebe176c2ee80a9004e05e43a4807f05de00cc070803908aa028410540398bba1d7c022802d092253bc013800b02f21d247b8801f00fe0bbc01980bf012602bc2c681fd097100ce005807f086a02fc02280a901ca05c43168156804f009c0058f71092204b40b782d0804f002c7b8801f015e1d7c02280a90922508c2788791079a00440079427005a53bc013858d02f2024c01982ef0451009e24880a9079a004c2ee80530971001e01380070152002c2488039008613c41e7803b828a4f2a01cc057000e008c24880a90016009c0198117086900be005804e804f001c005849102fa001c0178491001601140548dbb009600e4011803b087e018402a8077004d01860038491001601140548dbb009600bc01c8023007610fc0ca8055004e0c4490d821b241228bc11391f28077125c07388e90c42118c2994039807200ec02bc00b000e013e248817c8073008c003402f8152002c34984910152002c00387a1293e5004096838f008a113c14394ed0c2a00bc0b4886f01c21062017d3fd0071008e0228491005d001e075800b1b02002c00380a909220114a08802301aa0b641e44023828a116a003c4910046001c015816901c2013c22182712091013e003802b004612440b4804f000e01b2027c00b19ad00ce02280a9092200cc05e80c307960f342ee85db002612e403a402b808a124401540078922002c054800700ca1e840118dbb009e011424880bf0bdd013e0228055092205a416480e1004e0c4488e921b21ba491c13e8061097e1a82013d0df08c648f2003c0070c8a12449fe80a90bb2008c019802700760f2c44883cf0216010c03d403b89220b42013c491000e4ff401180a90c8a176401383cb05a1009e24893fd015200cc08580270076224402b83ce804f02e405580a9092203840ea8983277a004c1e789a4800f01a400380e10885001e011806904e202a42ec80450922039400381a907fe013a003c0a90bc60114072809f004601a413880070bb21244013803b079622441e7803100af063411440278152178c02280e5013e002c011806904e2001c21a85d91b7612442f780310796009c03c8dcc8063033c05c84af0009001e05485d9008a124401980070bde0f94072803111ea1bb41e7805680d302a4011849100d203840279411140d01a6005829519ad016614a8068804701ac31d802301c20a540058068804701ac31d863901d602a400584910046033403280f10ea20164087829a80eb03340498011001e1154016800480cb176402f83ca804701ac05486390bb2124401183cb112202e40af80950af60192035c4910016197c02287bf0c22124400580a9281e01141e440698886335a02cc52700be1d44a1180e7245e188418981d88097002c02540458922038c0358045019e033402c96710045011e366804680b30114066806b01c6013e2488056808b01ac07180a90922011404780b90126008c0278057882201a41cf82f92481013ea05955d026e0592025c0eb1b01011624880450136178c0a6804b017e0f9a025c0450136178c2ed80e300d6002c248865f02d1011e02584d906120162022c0f500ea011c03580e300161244b388023008a017c3cc8508808b01d4248806b01c659c4011807f092201ac07180752ce2008c02385870b0a037c005843501e21d443a5817100ae011407c8131009e06e438181e505ce508403e4075808e161c2c2806b01c6124404a81690a160f9c1f485e5003603c425c405780be02fc2c3858502ae14240b84047800a015c3398095000a015c00580750176011c7848eff0db21e6a03ac0f100ea00141998345035a069c05480cb04ce06ac03f8131010a07ec3a883330682227a03ac00506660d140d681a70152032c13381ab069201ac30881f10c3601d40dd807f010b1244002806b01c602a4042816880eb045440f40058b1a001404a406b81521244430957328220124a5785db0172026c03580cd099e01d42c68005866a001203ac1a706660d1406389a280d71244054807501c601ac07184910152558c03a905b24c60d64928407580ea55ca063c2672ecd02f60548491018a00ca05bc0eb244e02a400584910db21c9ca0792708147466c0519198816302b45f640a385fa465a04cc05f01390246031885b0ac603b2045d26b24ba0d2c92940858926000a041d043207e0e24823407984e602b4969827b26d901a603c8410804f01a497f931b004e422a03dc029045101e69318027248501ae23f82f906ce493a032c74d02a5016618990ca80974e0c26c80272171002606780c3001100c60618033019e002403593fd0016012ca778031280a) (ReplayFast.packedGroup 6 0x2340108337025d00b600181410a4e1a7c69b8b85095a10f200ec07f00060e8c02e805f0a4e00b409f8c17169a041c00e402d80fe000c1d180bf027900ae0038025004f0174220401d827e305c5a68bf7095a388405683de802f001c01380bf1306009c03f80250746017402f8017003a554401684ef01a600ac059922f0c4200ee17e9230805745fc8bd82fd22f9005e013802b243e00941d1805d00fe017c220915b2aa200b427780d3002d00ae01380250746017403f805f088200acaa8802d09de034c1cb80b322b20bf48ab402d80ba00f4a3b402780ba0094013805d004a0b8200bc3970165004600b9040801f00b48f282dd23c5002600486dd0dae003a004c0110011009600380248073012402680d2806f12ac09f803e804b0e8c02e805f002a00940054035817e0174b384033827e01c200bd0470696410a006c00d002e461c1a79188802f003400b82dd230900c604184f5073e0b748ed402f88160b7427b402d869e0d9c8f3401d803a112a00cc00700320e12015c007243e487417e921a804f0aa417e838d20a9007600e82fd07124cf2011d22d05fa48ba010c2e905d60da4ac7401f800e00541e8401da66a0d2c997401baa161bd200cc01905fa0e348424019a1060d3c97c4011800e1b4436c9314801f1b8c9924009800e4c5c36f9390800b003c002800902120044a1180892e6a012400c40118012004400d834f06b2017c9c7401b80220014004937b06fe017c2764011800a42dc00490c1064a13b400781090022012402f973480230044044800900333f6c04b4011800a0024084800f216e430419284ed00be508a007c009000a003c85b90c10696433a007c00f05ba0d3c9c2400fa7220d9c9bd4009800a4174004925306ce49aa004c009000a1332004c0090c1e524405f805f00fe1d441e58589014a0ea42554009a4ca41741ac9253000b0014004905d073e49aa004d671019e0024007809501121082007c0bf2ce10026b3880bf01390016002800927fa003c97282192649003e9228011000a007479596712816003c00d97348023001400e8f2b248a17840678019028e004400794050bda17641e584dd0225007680a8fd70c1e078200dc15d08de019a002c005001342a400480bf003500169228081000900661e38790800b0be432480050032223c110401985f20b74002938f1e56033c0e6822d2561001616e8f2b0032001400d80c92ace08b48fb401b80be0fa41f385d904dd006600180c507f5001604980cd08de008c002850507d20f9c00d9726801b140c819400b801600640038009017e0fe404c84410ea20074010800d003e1882010c007247e487c9188397021d00760048007017e0fe400584410e8a00043a88019026a02240ba815502563d94093801d24be487c918876b030d002e00c80070132002c2384019800e002405f83f90132006400a80b502e60ca40454019801202fc00383f900320084371800d003e486a010c007088205f41014019800e002405f83f9088204d40aa812b1eca0064101401d9b02001c00480bf07f201fc21a8099003a36ec00f800b08821d44310400b800e02240938009017e0fe404c801502e60f44005813a803f002400383b705fa11043148751245d00766e98baf1b9a02b401b4019800e0224093838280274f2c2ec83eb000e0264009847100120e8c3a880070881004e00483a3032a10d40318007013204d404481052c2e03ec04895bd02da03748248133054e1742005c00b007a03749e5800900fe539402c400b800e002c307860d02121d94204400b800e026407693cb003e05ec23881050182002c0318013086a0084ade82a709f9005e1b3834b2065004e00381028017001c00581030869002e003817b001603ec04c847101820edc00f8dd3175e373401b8d80801702e4044957280130274003c019017201142488013000e17bcad18009019e0324257947f0f4a51d2003c0130032001c054800b0922005c71f8043133e0f3c01d801e802f00640038491003a005c054800b0922503c0038727003b007400c80130152002c21f87a1028a500200ec007065200bc3398019000e124400bc05f0071004e00c8007008a1244072801d0026009c02f8047002d009e00c80450152124401585ef1452178c04f80308027007400380130c1e185400f40138032004c02f814c803f012c019801e8027011424880a9079e003c01688910032001c01880230452004c0908034802702a42488891003201141e7800f005a008c0098031045202e40868158804702e406684cf0009007602280e50152002c248817d09ae0074a08943e803b002c011849102fa05a200cc00b092200740be8019001602a4248940f0039006600e8491015200641e58007004e00e4027805126021d441d188e90805014602780070d7e489a027c0070db2001c36692708073029c36c86cd0a3d009e00e8045298a555c072401d800e009c00e80390046012e0278033264900e600e8027092202a400c83cb000e00e4027804b0db2433c9b883132709013e01986cd273d012e24880a900320f2c00e8007065210fa01cc0272445007600c80390039009e24880a900320f2c003800b004e19cc3d0804b007302a400594ec804f001c2488027007210fc01186df00e500e63688006804f001c0198007003f1b7c362932c8033)) (q (ReplayFast.packedGroup 4 0x1d4402e805f033e1102004c2a70f0a02ca002c007004d000600080030ea2017400c800700be00140048089000e000c3a8805d00be1104093801f0026002a004c4f108810016001875100110006003801900061d440bd805d00be0004ab980ee8003001c001813500ba0064002875102f61d2402f80890902049c02483d1279600040c04019800e017405f83f8802f01fc21a4003800e000a000c6bf010e0002001c003002e02fc02e96710e8a1d2c0448025074601fc04b800b0af61ecc4928f4f0082008c9184017804a017400c817b0a1e00c400b805d017e009400c807f085e1da40bd95c906c6016a00cc02500ba02fc2158440802f13ec0b5851320ad000e00c805d017e000c44780172805007601b84c6803300d40014017800602fc215400380ba001c00b80250146000c00e80250c41000e00e800700fe000c02e80bf003212f401d922e803301fc001805d00be04fc0a080190162305a00cc05d004a001c00e8021011a0e5c00c4021805601fc01687450e96005c1d1805d00be07f4097846900020cdc27c8021008248ba016c00700fe000c05f80d9023a048a00ec00700fe000c1d180bf003a047438480d8803b0e8c05f8d7d00fe01740018017000e00ac00e803d0746017c016403d8e9600941d1805d00fe017c08081670166) (q (ReplayFast.packedGroup 2 0x1d4402e80bf00be0004004800b2c0210ac006c40b005e144a005c05d017e28da004c001002e001c001875100ba017c005817b2c0211dc01c80970156001c02e80030ea205ec026800d00be559c3a78749017e01fc014800f00120c6c088803308cd0026004801d20da0462007c00f0021002e00080070006) (ReplayFast.packedGroup 1 0x3809d000202fc02e8009000e000c3a88005001a01bc00d400580061d4400280098002001c00187510dee017c02e9601000e0052000c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34552 : (runProg 6 (evenMask 217) (s34552,get4 s34552 0) p34552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h64 h72 h80 h84 h88 h91 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z6616,(R u1 Z3 1)⟩,⟨(R u20 Z941 20),Z4528,(R (R Z7408 u16 16) u80 80),(R u20 Z941 20)⟩,⟨Z1826,Z5264,Z1826,Z1826⟩,⟨(R u49 Z2527 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3814,(R Z6818 u88 88),(R u20 Z161 20)⟩,⟨Z1167,Z4676,Z7494,Z1167⟩,⟨Z1974,(R (R Z5484 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2763,(R Z6124 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z459,Z4119,Z6987,Z459⟩,⟨Z1385,(R Z4993 u91 91),(R Z7647 u88 88),Z1385⟩,⟨Z2213,(R (R Z5609 u39 39) u103 103),Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R (R Z6297 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4332,Z7245,(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),Z5123,Z7777,(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3273 64),(R Z6450 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z6668,(R u65 Z28 65)⟩,⟨(R u20 Z999 20),(R (R Z4559 u39 39) u103 103),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u20 Z999 20)⟩,⟨Z1847,Z5293,Z1847,Z1847⟩,⟨Z2575,Z6006,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z6839,(R u65 Z239 65)⟩,⟨Z1205,(R Z4909 u91 91),Z7524,Z1205⟩,⟨(R u72 Z2072 72),(R Z5522 u91 91),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2810 u39 39),Z6164,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z499,Z4151,(R (R Z7078 u16 16) u80 80),Z499⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5021 u39 39) u103 103),(R Z7670 u88 88),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2239,Z5633,Z2239,Z2239⟩,⟨Z2999,(R (R Z6321 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4390 u39 39) u103 103),(R (R Z7302 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5157 u39 39) u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2385 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z6482 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z6770,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4596,(R (R Z7446 u16 16) u80 80),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z5435 u39 39) u103 103),Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4054,Z6858,(R u72 Z288 72)⟩,⟨Z1322,Z4930,(R Z7572 u88 88),Z1322⟩,⟨Z2152,Z5547,Z2152,Z2152⟩,⟨Z2843,Z6208,Z2843,Z2843⟩⟩,⟨⟨Z522,Z4194,(R (R Z7173 u16 16) u80 80),Z522⟩,⟨(R u93 Z1494 93),Z5050,Z7702,(R u93 Z1494 93)⟩,⟨(R Z2266 u60 60),(R Z5666 u91 91),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3081 124),Z6366,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4440 u39 39) u103 103),Z7327,(R Z720 u80 80)⟩,⟨Z1749,Z5189,Z1749,Z1749⟩,⟨Z2472,Z5801,Z2472,Z2472⟩,⟨Z3434,Z6526,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R (R Z6790 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1139,(R (R Z4634 u39 39) u103 103),(R (R Z7466 u16 16) u80 80),Z1139⟩,⟨Z1940,Z5460,Z1940,Z1940⟩,⟨Z2681,Z6080,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z386 72),Z4086,(R (R Z6938 u16 16) u80 80),(R u72 Z386 72)⟩,⟨Z1350,(R (R Z4971 u39 39) u103 103),Z7614,Z1350⟩,⟨Z2182,Z5573,Z2182,Z2182⟩,⟨Z2859,Z6254,Z2859,Z2859⟩⟩,⟨⟨(R Z564 u91 91),Z4227,(R (R Z7197 u16 16) u80 80),(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5094 u39 39) u103 103),Z7742,(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u124 Z2285 124),(R Z5698 u91 91),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6414,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4494 u91 91),Z7357,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R (R Z5239 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z5842,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,Z6570,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z6632,(R u1 Z9 1)⟩,⟨(R Z985 u84 84),Z4534,(R (R Z7413 u16 16) u80 80),(R Z985 u84 84)⟩,⟨Z1830,Z5271,Z1830,Z1830⟩,⟨(R u49 Z2532 49),(R Z5982 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3823,(R Z6822 u88 88),Z176⟩,⟨Z1187,Z4691,(R Z7501 u88 88),Z1187⟩,⟨Z2041,Z5494,Z2041,Z2041⟩,⟨Z2773,Z6132,Z2773,Z2773⟩⟩,⟨⟨Z475,Z4124,(R (R Z7038 u16 16) u80 80),Z475⟩,⟨Z1416,(R Z5001 u91 91),(R Z7653 u88 88),Z1416⟩,⟨Z2219,Z5616,Z2219,Z2219⟩,⟨(R u62 Z2952 62),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z599,(R (R Z4338 u39 39) u103 103),Z7266,Z599⟩,⟨(R u93 Z1582 93),(R (R (R Z5130 u39 39) u91 91) u103 103),Z7787,(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z5734,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3284 64),(R Z6458 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z6696,(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),Z4564,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u20 Z1003 20)⟩,⟨Z1852,Z5306,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z3875,Z6843,Z264⟩,⟨(R u20 Z1212 20),(R (R Z4913 u39 39) u103 103),Z7532,(R u20 Z1212 20)⟩,⟨(R u72 Z2076 72),(R Z5528 u91 91),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2820,Z6178,Z2820,Z2820⟩⟩,⟨⟨Z503,(R (R Z4159 u39 39) u103 103),Z7085,Z503⟩,⟨(R u29 Z1477 29),(R (R Z5029 u39 39) u103 103),(R Z7675 u88 88),(R u29 Z1477 29)⟩,⟨Z2243,Z5639,Z2243,Z2243⟩,⟨(R Z3020 u60 60),(R (R Z6328 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4418,Z7307,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5165 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z5768,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,Z6494,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z6774,(R u65 Z68 65)⟩,⟨Z1091,Z4618,(R (R Z7450 u16 16) u80 80),Z1091⟩,⟨Z1869,Z5442,Z1869,Z1869⟩,⟨Z2628,(R Z6054 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z293,Z4066,Z6864,Z293⟩,⟨Z1329,Z4952,Z7578,Z1329⟩,⟨(R Z2159 u46 46),Z5553,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2847,Z6222,Z2847,Z2847⟩⟩,⟨⟨Z539,(R Z4206 u91 91),Z7177,Z539⟩,⟨(R u93 Z1498 93),Z5060,Z7709,(R u93 Z1498 93)⟩,⟨(R u124 Z2271 124),(R Z5675 u91 91),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3088 124),Z6380,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4454,(R Z7336 u88 88),(R Z746 u16 16)⟩,⟨Z1756,Z5215,Z1756,Z1756⟩,⟨(R (R Z2485 u80 80) u128 128),Z5813,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3455,Z6538,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z6795,(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z4647 u39 39) u103 103),(R (R Z7472 u16 16) u80 80),(R Z1144 u88 88)⟩,⟨(R Z1948 u46 46),Z5468,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2714 113),Z6088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4092 u39 39) u103 103),(R (R Z6942 u16 16) u80 80),(R (R u72 Z402 72) u88 88)⟩,⟨Z1356,Z4978,(R Z7633 u88 88),Z1356⟩,⟨Z2186,(R Z5587 u91 91),Z2186,Z2186⟩,⟨Z2872,Z6264,Z2872,Z2872⟩⟩,⟨⟨Z569,Z4238,Z7202,Z569⟩,⟨(R u93 Z1531 93),(R Z5103 u91 91),Z7748,(R u93 Z1531 93)⟩,⟨Z2290,Z5710,Z2290,Z2290⟩,⟨Z3211,Z6422,Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4511 u91 91),Z7380,Z883⟩,⟨(R Z1813 u103 103),(R Z5247 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,Z6578,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z6648,(R u65 Z20 65)⟩,⟨(R u20 Z991 20),Z4540,(R (R Z7418 u16 16) u80 80),(R u20 Z991 20)⟩,⟨Z1834,Z5279,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z5990,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3843,(R Z6826 u88 88),(R u72 Z185 72)⟩,⟨(R Z1195 u88 88),Z4706,(R Z7507 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5502,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2783,Z6142,Z2783,Z2783⟩⟩,⟨⟨Z488,Z4139,(R Z7056 u88 88),Z488⟩,⟨(R u20 Z1424 20),Z5007,(R Z7657 u88 88),(R u20 Z1424 20)⟩,⟨Z2225,Z5621,Z2225,Z2225⟩,⟨(R u124 Z2975 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z606,Z4350,(R (R Z7294 u16 16) u80 80),Z606⟩,⟨(R u93 Z1595 93),Z5141,Z7803,(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z6466 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z6755,(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),Z4586,(R (R Z7436 u16 16) u80 80),(R u20 Z1007 20)⟩,⟨Z1856,(R (R Z5423 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6022,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3879,Z6848,(R u72 Z276 72)⟩,⟨(R u29 Z1255 29),Z4922,Z7547,(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),(R Z6188 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z507,Z4164,(R Z7095 u88 88),Z507⟩,⟨(R u93 Z1486 93),(R (R Z5035 u39 39) u103 103),Z7689,(R u93 Z1486 93)⟩,⟨Z2249,(R Z5653 u91 91),Z2249,Z2249⟩,⟨(R u124 Z3028 124),(R (R Z6336 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4426,Z7314,(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5171 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z5775,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3384,Z6504,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R Z6782 u16 16) u80 80),Z87⟩,⟨Z1107,(R (R Z4624 u39 39) u103 103),(R (R Z7455 u16 16) u80 80),Z1107⟩,⟨(R u109 Z1905 109),(R Z5449 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),Z6062,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4075 u91 91),Z6872,(R u72 Z328 72)⟩,⟨Z1335,(R (R Z4958 u39 39) u103 103),Z7585,Z1335⟩,⟨Z2166,(R (R Z5559 u39 39) u103 103),Z2166,Z2166⟩,⟨(R u64 Z2851 64),(R (R Z6236 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z547,Z4211,(R (R Z7189 u16 16) u80 80),Z547⟩,⟨(R u29 Z1502 29),Z5067,Z7724,(R u29 Z1502 29)⟩,⟨Z2275,(R (R (R Z5682 u39 39) u91 91) u103 103),Z2275,Z2275⟩,⟨(R u124 Z3098 124),Z6394,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z767,(R Z4475 u91 91),(R Z7340 u88 88),Z767⟩,⟨Z1762,Z5221,Z1762,Z1762⟩,⟨(R u49 Z2491 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z6546,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,Z6803,(R u65 Z125 65)⟩,⟨Z1148,Z4654,(R (R Z7479 u16 16) u80 80),Z1148⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨Z2731,Z6096,Z2731,Z2731⟩⟩,⟨⟨Z406,Z4098,Z6956,Z406⟩,⟨Z1368,Z4982,(R Z7638 u88 88),Z1368⟩,⟨Z2196,(R Z5594 u91 91),Z2196,Z2196⟩,⟨(R Z2889 u88 88),Z6272,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z579,Z4252,Z7221,Z579⟩,⟨Z1553,Z5110,Z7754,Z1553⟩,⟨(R u109 Z2313 109),Z5718,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),Z6430,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z927,Z4519,(R (R Z7400 u16 16) u80 80),Z927⟩,⟨Z1818,(R Z5253 u91 91),Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3569,Z6588,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z6660,(R u65 Z24 65)⟩,⟨(R u20 Z995 20),Z4555,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u20 Z995 20)⟩,⟨Z1838,(R (R Z5286 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z5998,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3852,Z6832,(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z4904,Z7516,(R Z1199 u88 88)⟩,⟨Z2068,Z5515,Z2068,Z2068⟩,⟨Z2787,Z6154,Z2787,Z2787⟩⟩,⟨⟨Z495,(R Z4144 u91 91),(R (R (R Z7070 u16 16) u80 80) u88 88),Z495⟩,⟨Z1451,Z5014,(R Z7663 u88 88),Z1451⟩,⟨Z2235,(R (R Z5627 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z2987 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4366,(R (R Z7298 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5149 u39 39) u103 103),Z7818,(R Z1627 u16 16)⟩,⟨(R u109 Z2364 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,(R Z6474 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R (R Z6764 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z1014 20),(R (R Z4591 u39 39) u103 103),(R (R Z7440 u16 16) u80 80),(R u20 Z1014 20)⟩,⟨Z1860,Z5430,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6034,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3958,Z6852,(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),Z4926,(R Z7568 u88 88),(R u93 Z1299 93)⟩,⟨Z2133,Z5542,Z2133,Z2133⟩,⟨(R Z2839 u103 103),Z6198,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z511,Z4174,(R Z7110 u88 88),Z511⟩,⟨(R u93 Z1490 93),Z5041,Z7694,(R u93 Z1490 93)⟩,⟨Z2257,(R Z5657 u91 91),Z2257,Z2257⟩,⟨Z3037,(R Z6354 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z714,Z4432,Z7321,Z714⟩,⟨Z1723,Z5177,Z1723,Z1723⟩,⟨(R u64 Z2441 64),(R (R Z5791 u39 39) u103 103),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3417,Z6512,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R (R Z6786 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1117,(R (R Z4630 u39 39) u103 103),(R (R Z7461 u16 16) u80 80),Z1117⟩,⟨Z1925,(R (R Z5456 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2666,Z6070,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z334 72),Z4080,(R (R Z6932 u16 16) u80 80),(R u72 Z334 72)⟩,⟨Z1346,Z4965,Z7605,Z1346⟩,⟨Z2176,(R (R Z5565 u39 39) u103 103),Z2176,Z2176⟩,⟨(R u64 Z2855 64),(R Z6246 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z560,Z4219,(R (R Z7193 u16 16) u80 80),Z560⟩,⟨(R u29 Z1506 29),Z5088,Z7736,(R u29 Z1506 29)⟩,⟨(R u124 Z2280 124),(R Z5689 u91 91),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3102 124),Z6406,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4487 u91 91),Z7353,(R Z774 u80 80)⟩,⟨(R Z1786 u39 39),Z5230,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z6556,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z6810,(R u65 Z129 65)⟩,⟨Z1154,Z4660,(R (R Z7484 u16 16) u80 80),Z1154⟩,⟨Z1969,Z5480,Z1969,Z1969⟩,⟨(R u62 Z2749 62),Z6114,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4106,(R Z6975 u88 88),(R u65 Z441 65)⟩,⟨Z1381,Z4987,(R Z7643 u88 88),Z1381⟩,⟨Z2209,Z5601,Z2209,Z2209⟩,⟨Z2893,Z6282,Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),(R Z4322 u91 91),(R Z7234 u88 88),(R Z586 u16 16)⟩,⟨(R u29 Z1557 29),Z5116,Z7770,(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),Z5724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6438,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4523 u39 39) u103 103),(R (R Z7404 u16 16) u80 80),(R Z932 u84 84)⟩,⟨Z1822,(R (R Z5260 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2522,Z5964,Z2522,Z2522⟩,⟨Z3575,Z6602,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z6620,(R u1 Z4 1)⟩,⟨Z962,Z4530,(R (R Z7409 u16 16) u80 80),Z962⟩,⟨Z1827,Z5267,Z1827,Z1827⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3816,(R Z6819 u88 88),(R Z163 u8 8)⟩,⟨Z1169,Z4678,Z7495,Z1169⟩,⟨Z1975,(R (R Z5487 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2764,Z6126,Z2764,Z2764⟩⟩,⟨⟨Z463,Z4120,Z6989,Z463⟩,⟨Z1413,(R (R (R Z4994 u39 39) u91 91) u103 103),(R Z7648 u88 88),Z1413⟩,⟨Z2215,Z5610,Z2215,Z2215⟩,⟨(R u113 Z2939 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z593,Z4333,Z7246,Z593⟩,⟨(R u29 Z1568 29),Z5126,Z7778,(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6452 u88 88),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z6676,(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),(R (R Z4560 u39 39) u103 103),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u20 Z1000 20)⟩,⟨Z1848,Z5298,Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3868,Z6840,Z244⟩,⟨(R u20 Z1206 20),Z4910,Z7525,(R u20 Z1206 20)⟩,⟨Z2073,(R (R (R Z5524 u39 39) u91 91) u103 103),Z2073,Z2073⟩,⟨Z2815,Z6170,Z2815,Z2815⟩⟩,⟨⟨Z500,Z4152,(R (R Z7080 u16 16) u80 80),Z500⟩,⟨(R u29 Z1469 29),Z5022,(R Z7671 u88 88),(R u29 Z1469 29)⟩,⟨Z2240,Z5634,Z2240,Z2240⟩,⟨Z3011,(R (R Z6322 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4392 u39 39) u103 103),(R (R Z7303 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5159,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2386 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z6484 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z6771,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4599,(R (R Z7447 u16 16) u80 80),(R u93 Z1077 93)⟩,⟨Z1865,Z5436,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z6046,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4055,Z6860,(R u72 Z289 72)⟩,⟨Z1323,Z4932,(R Z7574 u88 88),Z1323⟩,⟨Z2156,Z5550,Z2156,Z2156⟩,⟨Z2844,Z6210,Z2844,Z2844⟩⟩,⟨⟨Z525,Z4195,Z7174,Z525⟩,⟨(R u93 Z1495 93),Z5053,Z7705,(R u93 Z1495 93)⟩,⟨(R Z2268 u60 60),(R Z5668 u91 91),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3082 124),Z6368,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4442,Z7328,(R Z721 u80 80)⟩,⟨Z1752,Z5209,Z1752,Z1752⟩,⟨(R Z2482 u128 128),Z5802,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3451,Z6528,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R (R Z6791 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z4635 u39 39) u103 103),(R (R Z7468 u16 16) u80 80),Z1140⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4088,(R (R Z6939 u16 16) u80 80),(R u72 Z392 72)⟩,⟨Z1353,Z4973,Z7615,Z1353⟩,⟨Z2183,Z5576,Z2183,Z2183⟩,⟨(R u64 Z2860 64),Z6256,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z565,Z4231,(R (R Z7198 u16 16) u80 80),Z565⟩,⟨(R u93 Z1527 93),Z5096,Z7743,(R u93 Z1527 93)⟩,⟨Z2286,(R Z5701 u91 91),Z2286,Z2286⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6416,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4495 u91 91),Z7362,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,Z5242,Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z5846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z6572,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z6636,(R u1 Z10 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4535,(R (R Z7415 u16 16) u80 80),(R (R Z986 u84 84) u91 91)⟩,⟨Z1831,Z5273,Z1831,Z1831⟩,⟨(R u113 Z2549 113),(R Z5984 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3824,(R Z6823 u88 88),(R u72 Z178 72)⟩,⟨Z1190,Z4692,(R Z7503 u88 88),Z1190⟩,⟨Z2042,Z5495,Z2042,Z2042⟩,⟨Z2776,Z6134,Z2776,Z2776⟩⟩,⟨⟨Z478,Z4131,Z7039,Z478⟩,⟨(R u20 Z1418 20),(R (R Z5004 u39 39) u103 103),(R Z7654 u88 88),(R u20 Z1418 20)⟩,⟨Z2220,(R (R Z5617 u39 39) u103 103),Z2220,Z2220⟩,⟨(R u62 Z2963 62),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z600,(R (R Z4339 u39 39) u103 103),Z7281,Z600⟩,⟨(R u93 Z1583 93),(R Z5132 u91 91),Z7788,(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),Z5737,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z6460 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z6704,(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),Z4568,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u20 Z1004 20)⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6016,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3876,Z6844,Z267⟩,⟨(R u20 Z1214 20),Z4916,Z7533,(R u20 Z1214 20)⟩,⟨Z2083,(R Z5531 u91 91),Z2083,Z2083⟩,⟨Z2822,Z6182,Z2822,Z2822⟩⟩,⟨⟨Z504,(R (R Z4160 u39 39) u103 103),Z7086,Z504⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5030 u39 39) u103 103),(R Z7676 u88 88),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2244,Z5642,Z2244,Z2244⟩,⟨(R Z3021 u60 60),(R (R Z6330 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4422 u91 91),(R Z7308 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5166 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z5770,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,Z6496,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z6779 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1095,Z4619,(R (R Z7451 u16 16) u80 80),Z1095⟩,⟨Z1870,(R Z5443 u91 91),Z1870,Z1870⟩,⟨(R u20 Z2644 20),(R Z6056 u88 88),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z298,Z4070,Z6865,Z298⟩,⟨Z1330,(R Z4954 u91 91),Z7581,Z1330⟩,⟨(R Z2161 u46 46),Z5554,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u64 Z2848 64),Z6224,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z542,(R Z4207 u91 91),Z7181,Z542⟩,⟨(R u93 Z1499 93),(R Z5061 u91 91),Z7713,(R u93 Z1499 93)⟩,⟨Z2272,(R Z5676 u91 91),Z2272,Z2272⟩,⟨(R u124 Z3092 124),Z6382,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4466,(R Z7337 u88 88),(R Z747 u16 16)⟩,⟨Z1759,Z5216,Z1759,Z1759⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5818 u39 39) u103 103),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3456,Z6540,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z6799,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z4648 u39 39) u103 103),(R (R Z7474 u16 16) u80 80),(R Z1145 u88 88)⟩,⟨(R Z1949 u46 46),Z5469,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2719 113),Z6090,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4094,(R (R Z6944 u16 16) u80 80),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1357,(R Z4979 u91 91),(R Z7634 u88 88),Z1357⟩,⟨Z2187,(R Z5589 u91 91),Z2187,Z2187⟩,⟨Z2878,Z6266,Z2878,Z2878⟩⟩,⟨⟨Z573,Z4239,Z7213,Z573⟩,⟨(R u93 Z1532 93),Z5104,Z7749,(R u93 Z1532 93)⟩,⟨(R u45 Z2308 45),Z5713,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3216 64),Z6424,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4515,Z7381,(R u20 Z894 20)⟩,⟨(R Z1814 u103 103),(R Z5248 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z5859,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3542,Z6580,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z6654,(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z4550,(R (R Z7419 u16 16) u80 80),(R u20 Z992 20)⟩,⟨Z1835,Z5280,Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3847,Z6829,(R Z191 u84 84)⟩,⟨(R Z1196 u88 88),Z4718,(R Z7509 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5505,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2784 u126 126),Z6146,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z489,Z4140,Z7064,Z489⟩,⟨Z1425,Z5008,(R Z7660 u88 88),Z1425⟩,⟨Z2229,Z5624,Z2229,Z2229⟩,⟨(R u124 Z2976 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z607,Z4351,(R (R (R Z7295 u16 16) u80 80) u88 88),Z607⟩,⟨(R Z1604 u91 91),Z5142,Z7804,(R Z1604 u91 91)⟩,⟨(R u109 Z2359 109),Z5743,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3323,(R Z6468 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,Z6756,(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),Z4587,(R (R Z7437 u16 16) u80 80),(R u20 Z1008 20)⟩,⟨Z1857,Z5425,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6024,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3881,Z6849,(R u72 Z277 72)⟩,⟨(R u29 Z1266 29),Z4923,Z7549,(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z5537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z6190,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z508,Z4166,Z7099,Z508⟩,⟨(R u93 Z1487 93),Z5036,Z7690,(R u93 Z1487 93)⟩,⟨Z2251,(R Z5654 u91 91),Z2251,Z2251⟩,⟨(R u124 Z3030 124),(R (R Z6342 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4427,Z7315,(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5172,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z5778,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z6506,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R (R Z6783 u16 16) u80 80),Z88⟩,⟨Z1108,(R (R Z4626 u39 39) u103 103),(R (R Z7456 u16 16) u80 80),Z1108⟩,⟨(R u109 Z1906 109),(R Z5450 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,Z6064,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z329 72),(R Z4076 u91 91),Z6874,(R u72 Z329 72)⟩,⟨Z1341,Z4960,Z7590,Z1341⟩,⟨Z2170,(R (R Z5560 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2852,Z6238,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4212,(R (R (R Z7190 u16 16) u80 80) u88 88),Z551⟩,⟨(R u29 Z1503 29),Z5068,Z7733,(R u29 Z1503 29)⟩,⟨(R u124 Z2276 124),(R (R (R Z5683 u39 39) u91 91) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6401 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4483 u39 39) u91 91) u103 103),(R Z7341 u88 88),(R Z771 u80 80)⟩,⟨Z1763,(R Z5223 u91 91),Z1763,Z1763⟩,⟨(R u49 Z2496 49),(R (R Z5824 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,Z6548,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z6806 u88 88),(R u65 Z126 65)⟩,⟨Z1149,Z4655,(R (R Z7480 u16 16) u80 80),Z1149⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨Z2734,Z6106,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R Z6959 u88 88),(R u1 Z408 1)⟩,⟨Z1369,(R (R Z4983 u39 39) u103 103),(R Z7639 u88 88),Z1369⟩,⟨Z2197,(R Z5597 u91 91),Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u128 128),Z6276,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z580,Z4314,Z7225,Z580⟩,⟨(R u29 Z1554 29),Z5111,Z7757,(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z6432,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z928,Z4520,(R (R Z7401 u16 16) u80 80),Z928⟩,⟨Z1819,(R Z5254 u91 91),Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z5958,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,Z6592,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z6662,(R u65 Z25 65)⟩,⟨(R u20 Z996 20),Z4556,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u20 Z996 20)⟩,⟨Z1840,(R (R Z5287 u39 39) u103 103),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6000,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z6833,(R u65 Z227 65)⟩,⟨Z1200,Z4906,Z7517,Z1200⟩,⟨(R u72 Z2069 72),Z5516,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2789,Z6156,Z2789,Z2789⟩⟩,⟨⟨Z496,Z4146,(R (R Z7071 u16 16) u80 80),Z496⟩,⟨(R u124 Z1452 124),Z5015,(R Z7667 u88 88),(R u124 Z1452 124)⟩,⟨Z2236,(R (R Z5628 u39 39) u103 103),Z2236,Z2236⟩,⟨(R u124 Z2988 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4368,(R (R Z7299 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5150,Z7819,(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2381 u126 126),Z5754,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3328,(R Z6476 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z6766,(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4592 u39 39) u103 103),(R (R Z7442 u16 16) u80 80),Z1042⟩,⟨Z1861,(R Z5431 u91 91),Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6036,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4050,Z6853,(R u72 Z285 72)⟩,⟨(R Z1304 u91 91),Z4927,(R Z7569 u88 88),(R Z1304 u91 91)⟩,⟨Z2136,(R (R Z5543 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2840,Z6200,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4186,(R Z7111 u88 88),Z512⟩,⟨(R u93 Z1491 93),Z5043,Z7697,(R u93 Z1491 93)⟩,⟨Z2260,(R Z5658 u91 91),Z2260,Z2260⟩,⟨Z3042,(R Z6356 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z715,Z4434,Z7323,Z715⟩,⟨Z1733,Z5179,Z1733,Z1733⟩,⟨(R u64 Z2452 64),(R (R Z5792 u39 39) u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3430,Z6516,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R (R Z6787 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1119,(R (R Z4631 u39 39) u103 103),(R (R Z7462 u16 16) u80 80),Z1119⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨(R u124 Z2668 124),Z6074,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4082,(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z352 u103 103)⟩,⟨Z1347,(R Z4967 u91 91),Z7608,Z1347⟩,⟨Z2177,Z5566,Z2177,Z2177⟩,⟨Z2856,(R Z6248 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4223 u39 39) u103 103),(R (R Z7194 u16 16) u80 80),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5089,Z7737,(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2281,(R Z5693 u91 91),Z2281,Z2281⟩,⟨(R (R u124 Z3103 124) u128 128),Z6408,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z776,(R Z4488 u91 91),Z7354,Z776⟩,⟨(R Z1787 u39 39),Z5234,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z5834 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z6558,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z6811,(R u65 Z130 65)⟩,⟨Z1155,Z4670,(R (R Z7486 u16 16) u80 80),Z1155⟩,⟨Z1971,(R (R Z5481 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2750,Z6118,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4107,(R Z6977 u88 88),(R u65 Z446 65)⟩,⟨Z1382,Z4990,(R Z7644 u88 88),Z1382⟩,⟨Z2210,Z5602,Z2210,Z2210⟩,⟨(R u49 Z2895 49),Z6284,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4326,Z7238,(R Z587 u16 16)⟩,⟨(R u29 Z1564 29),Z5117,Z7771,(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6440,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4524 u39 39) u103 103),(R (R Z7405 u16 16) u80 80),(R Z933 u84 84)⟩,⟨Z1823,Z5261,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z5966,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3577,Z6604,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z6624,(R u1 Z6 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4531,(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z983 u84 84) u91 91)⟩,⟨Z1828,(R (R Z5269 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3818,(R Z6820 u88 88),(R u72 Z172 72)⟩,⟨Z1170,Z4679,Z7496,Z1170⟩,⟨Z1976,Z5490,Z1976,Z1976⟩,⟨Z2770,Z6128,Z2770,Z2770⟩⟩,⟨⟨Z471,Z4122,Z7010,Z471⟩,⟨Z1414,(R Z4997 u91 91),(R Z7649 u88 88),Z1414⟩,⟨Z2217,Z5611,Z2217,Z2217⟩,⟨Z2942,(R (R Z6300 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z594,Z4334,Z7257,Z594⟩,⟨(R u29 Z1569 29),(R Z5127 u91 91),Z7782,(R u29 Z1569 29)⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6454 u88 88),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z6680,(R u65 Z30 65)⟩,⟨(R u20 Z1001 20),Z4562,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u20 Z1001 20)⟩,⟨Z1850,Z5299,Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6010,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3873,Z6841,Z247⟩,⟨(R u20 Z1208 20),Z4911,Z7526,(R u20 Z1208 20)⟩,⟨(R u72 Z2074 72),(R Z5526 u91 91),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2817,(R (R Z6174 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z501,Z4155,Z7082,Z501⟩,⟨(R u29 Z1473 29),Z5025,(R Z7673 u88 88),(R u29 Z1473 29)⟩,⟨Z2241,Z5637,Z2241,Z2241⟩,⟨Z3018,(R (R Z6324 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R (R Z7304 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5161,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2394 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z6486 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z6772,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4603,(R (R Z7448 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨Z1867,Z5438,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6050,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z4056,Z6861,Z290⟩,⟨Z1327,Z4933,(R Z7575 u88 88),Z1327⟩,⟨(R Z2157 u46 46),(R (R Z5551 u39 39) u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u64 Z2845 64),Z6212,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z531,Z4202,Z7175,Z531⟩,⟨(R u93 Z1496 93),Z5058,Z7706,(R u93 Z1496 93)⟩,⟨Z2269,(R Z5671 u91 91),Z2269,Z2269⟩,⟨(R u124 Z3086 124),Z6374,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z724,Z4450,Z7329,Z724⟩,⟨Z1753,(R Z5210 u91 91),Z1753,Z1753⟩,⟨(R Z2483 u80 80),Z5806,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3452,Z6534,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z6793,(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R (R Z4636 u39 39) u103 103),(R (R Z7469 u16 16) u80 80),(R Z1142 u88 88)⟩,⟨(R Z1945 u46 46),(R (R Z5465 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2693 49),Z6084,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4090 u39 39) u103 103),(R (R Z6940 u16 16) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1354,Z4974,Z7618,Z1354⟩,⟨Z2184,Z5577,Z2184,Z2184⟩,⟨Z2867,Z6258,Z2867,Z2867⟩⟩,⟨⟨Z567,Z4232,(R (R Z7199 u16 16) u80 80),Z567⟩,⟨(R u93 Z1528 93),Z5098,Z7745,(R u93 Z1528 93)⟩,⟨(R u124 Z2287 124),(R Z5704 u91 91),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6418,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4498 u91 91),Z7364,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,Z5243,Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z5849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3533,Z6574,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z6640,(R u1 Z18 1)⟩,⟨(R Z988 u91 91),Z4538,(R (R Z7416 u16 16) u80 80),(R Z988 u91 91)⟩,⟨Z1832,Z5276,Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z5986,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3825,(R Z6824 u88 88),(R u72 Z180 72)⟩,⟨Z1191,Z4694,(R Z7505 u88 88),Z1191⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6136,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z483,Z4134,Z7054,Z483⟩,⟨Z1419,Z5005,(R Z7655 u88 88),Z1419⟩,⟨Z2223,Z5619,Z2223,Z2223⟩,⟨(R u62 Z2965 62),(R (R Z6306 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z601,(R (R Z4340 u39 39) u103 103),Z7283,Z601⟩,⟨(R u93 Z1593 93),(R Z5137 u91 91),Z7797,(R u93 Z1593 93)⟩,⟨(R u109 Z2328 109),Z5738,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z6462 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z6720,Z35⟩,⟨(R u20 Z1005 20),Z4572,(R (R Z7434 u16 16) u80 80),(R u20 Z1005 20)⟩,⟨Z1854,Z5420,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6018,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,Z6845,(R Z270 u8 8)⟩,⟨(R u20 Z1219 20),Z4917,Z7534,(R u20 Z1219 20)⟩,⟨(R u45 Z2084 45),(R (R Z5534 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,Z6184,Z2828,Z2828⟩⟩,⟨⟨Z505,Z4162,Z7089,Z505⟩,⟨(R u93 Z1484 93),(R (R Z5031 u39 39) u103 103),(R Z7678 u88 88),(R u93 Z1484 93)⟩,⟨Z2246,Z5646,Z2246,Z2246⟩,⟨(R Z3023 u60 60),(R (R Z6332 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4423 u91 91),Z7309,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5167 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z5773,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z6498,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z6780 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1098,Z4620,(R (R Z7453 u16 16) u80 80),Z1098⟩,⟨(R u45 Z1880 45),(R Z5444 u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u20 Z2647 20),Z6058,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z300,Z4072,Z6866,Z300⟩,⟨Z1332,Z4956,Z7582,Z1332⟩,⟨(R Z2162 u46 46),Z5555,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u64 Z2849 64),Z6228,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z543,(R Z4208 u91 91),Z7185,Z543⟩,⟨Z1500,Z5062,Z7715,Z1500⟩,⟨Z2273,(R Z5679 u91 91),Z2273,Z2273⟩,⟨(R u124 Z3093 124),Z6386,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4467,(R Z7338 u88 88),(R Z748 u16 16)⟩,⟨Z1760,Z5217,Z1760,Z1760⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z5819 u39 39) u103 103),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3458,Z6542,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z6800,(R u65 Z117 65)⟩,⟨Z1146,Z4651,(R (R Z7475 u16 16) u80 80),Z1146⟩,⟨(R Z1950 u46 46),Z5472,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2720 113),Z6092,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4095,(R Z6947 u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1358,Z4980,(R Z7636 u88 88),Z1358⟩,⟨Z2188,(R (R (R Z5590 u39 39) u91 91) u103 103),Z2188,Z2188⟩,⟨(R Z2887 u128 128),Z6268,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z574,Z4240,(R Z7215 u88 88),Z574⟩,⟨(R u93 Z1534 93),(R (R Z5107 u39 39) u103 103),Z7750,(R u93 Z1534 93)⟩,⟨(R u45 Z2310 45),Z5716,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3237 u61 61),Z6426,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z908,Z4516,(R (R Z7398 u16 16) u80 80),Z908⟩,⟨Z1815,(R Z5249 u91 91),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z5865,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,Z6584,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z6656,(R u65 Z22 65)⟩,⟨(R u20 Z993 20),Z4551,(R (R Z7420 u16 16) u80 80),(R u20 Z993 20)⟩,⟨Z1836,Z5284,Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z5994,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3848,Z6830,Z194⟩,⟨(R Z1197 u88 88),Z4719,(R Z7510 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2056 u8 8),Z5511,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2785 u126 126),Z6148,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z491,(R Z4142 u91 91),(R (R Z7068 u16 16) u80 80),Z491⟩,⟨(R u20 Z1427 20),Z5012,(R Z7661 u88 88),(R u20 Z1427 20)⟩,⟨Z2231,(R (R Z5625 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2982,(R (R Z6312 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z611,Z4354,(R (R Z7296 u16 16) u80 80),Z611⟩,⟨Z1606,Z5143,Z7806,Z1606⟩,⟨(R u109 Z2360 109),Z5746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,(R Z6470 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,Z6758,(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),Z4588,(R (R Z7438 u16 16) u80 80),(R u20 Z1009 20)⟩,⟨Z1858,Z5426,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3883,Z6850,Z281⟩,⟨(R u93 Z1286 93),Z4924,Z7558,(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),Z6192,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z509,Z4167,Z7100,Z509⟩,⟨(R u93 Z1488 93),Z5037,Z7691,(R u93 Z1488 93)⟩,⟨Z2253,(R (R (R Z5655 u39 39) u91 91) u103 103),Z2253,Z2253⟩,⟨(R u124 Z3031 124),(R (R Z6344 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4430,Z7318,(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5173,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z5779,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3390,Z6508,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R (R Z6784 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z4627 u39 39) u103 103),(R (R Z7457 u16 16) u80 80),Z1111⟩,⟨(R Z1920 u103 103),(R Z5453 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2662 124),Z6066,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4078,Z6875,(R u72 Z331 72)⟩,⟨Z1344,Z4961,Z7591,Z1344⟩,⟨Z2171,(R (R Z5561 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2853,Z6242,Z2853,Z2853⟩⟩,⟨⟨Z556,Z4215,(R (R Z7191 u16 16) u80 80),Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5069,Z7734,(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2278 124),(R (R (R Z5686 u39 39) u91 91) u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6402 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4484 u39 39) u91 91) u103 103),Z7346,(R Z772 u80 80)⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨(R u49 Z2498 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3464,Z6550,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z6807,(R u65 Z127 65)⟩,⟨Z1151,Z4656,(R (R Z7481 u16 16) u80 80),Z1151⟩,⟨Z1963,Z5476,Z1963,Z1963⟩,⟨(R u62 Z2742 62),Z6108,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,Z6964,(R u65 Z434 65)⟩,⟨Z1370,Z4985,(R Z7640 u88 88),Z1370⟩,⟨Z2198,Z5599,Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u128 128),Z6278,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z581,Z4316,(R Z7227 u88 88),Z581⟩,⟨(R u29 Z1555 29),Z5114,Z7759,(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),Z6434,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4521 u39 39) u103 103),(R (R Z7402 u16 16) u80 80),(R Z930 u84 84)⟩,⟨Z1820,(R Z5257 u91 91),Z1820,Z1820⟩,⟨(R u113 Z2520 113),Z5960,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3572,Z6594,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z6664,(R u65 Z26 65)⟩,⟨(R u20 Z997 20),(R (R Z4557 u39 39) u103 103),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u20 Z997 20)⟩,⟨Z1845,(R (R Z5288 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2558 113),Z6002,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3857,Z6834,(R u65 Z232 65)⟩,⟨(R u20 Z1202 20),Z4907,Z7519,(R u20 Z1202 20)⟩,⟨Z2070,Z5520,Z2070,Z2070⟩,⟨Z2796,Z6160,Z2796,Z2796⟩⟩,⟨⟨Z497,Z4147,(R (R Z7072 u16 16) u80 80),Z497⟩,⟨(R u124 Z1455 124),Z5017,(R Z7668 u88 88),(R u124 Z1455 124)⟩,⟨Z2237,(R (R Z5631 u39 39) u103 103),Z2237,Z2237⟩,⟨Z2992,(R (R Z6318 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z615,Z4382,(R (R Z7300 u16 16) u80 80),Z615⟩,⟨(R (R Z1654 u88 88) u128 128),Z5153,Z7823,(R (R Z1654 u88 88) u128 128)⟩,⟨Z2382,Z5757,Z2382,Z2382⟩,⟨Z3333,(R Z6478 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R Z6767 u88 88),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4594,(R (R Z7444 u16 16) u80 80),(R u29 Z1044 29)⟩,⟨Z1862,Z5432,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6038,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4051,Z6856,(R u72 Z286 72)⟩,⟨Z1307,Z4928,(R Z7570 u88 88),Z1307⟩,⟨Z2150,Z5544,Z2150,Z2150⟩,⟨Z2841,Z6202,Z2841,Z2841⟩⟩,⟨⟨Z518,Z4187,Z7148,Z518⟩,⟨(R u93 Z1492 93),Z5046,Z7699,(R u93 Z1492 93)⟩,⟨(R Z2263 u60 60),(R Z5659 u91 91),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3051 u91 91),Z6358,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4438 u39 39) u103 103),Z7324,(R Z718 u80 80)⟩,⟨Z1735,Z5182,Z1735,Z1735⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5795 u39 39) u103 103),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3432,Z6518,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R (R Z6788 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1120,(R (R Z4632 u39 39) u103 103),(R (R Z7463 u16 16) u80 80),Z1120⟩,⟨Z1936,Z5458,Z1936,Z1936⟩,⟨(R u124 Z2671 124),Z6076,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4083,(R (R Z6936 u16 16) u80 80),(R u72 Z380 72)⟩,⟨Z1348,Z4969,Z7612,Z1348⟩,⟨Z2179,Z5567,Z2179,Z2179⟩,⟨(R u64 Z2857 64),Z6250,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4224 u39 39) u103 103),(R (R Z7195 u16 16) u80 80),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),(R Z5090 u91 91),Z7738,(R u29 Z1508 29)⟩,⟨(R u124 Z2282 124),(R Z5694 u91 91),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6410,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4491 u91 91),Z7355,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R Z5235 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),Z5838,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z6560,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3811,Z6812,Z139⟩,⟨Z1158,Z4671,(R Z7489 u88 88),Z1158⟩,⟨Z1972,(R (R Z5482 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u62 Z2754 62),Z6120,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4108,(R Z6979 u88 88),(R u65 Z447 65)⟩,⟨Z1383,(R Z4991 u91 91),(R Z7645 u88 88),Z1383⟩,⟨Z2211,Z5603,Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6286,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4327,Z7239,(R Z588 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5119 u39 39) u103 103),Z7773,(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6442,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z934,Z4526,(R (R Z7406 u16 16) u80 80),Z934⟩,⟨Z1824,Z5262,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z6608,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z6630,(R u1 Z8 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4532,(R (R Z7412 u16 16) u80 80),(R (R Z984 u84 84) u91 91)⟩,⟨Z1829,Z5270,Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3821,(R Z6821 u88 88),(R u72 Z174 72)⟩,⟨Z1172,Z4680,Z7498,Z1172⟩,⟨Z2030,Z5493,Z2030,Z2030⟩,⟨Z2772,Z6130,Z2772,Z2772⟩⟩,⟨⟨Z472,Z4123,Z7017,Z472⟩,⟨(R u20 Z1415 20),(R Z4998 u91 91),(R Z7652 u88 88),(R u20 Z1415 20)⟩,⟨Z2218,Z5613,Z2218,Z2218⟩,⟨Z2946,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z595,Z4336,Z7259,Z595⟩,⟨(R u93 Z1581 93),(R Z5129 u91 91),Z7783,(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z5733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6456 u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z6692,(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),Z4563,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u20 Z1002 20)⟩,⟨Z1851,Z5302,Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3874,Z6842,Z255⟩,⟨Z1210,Z4912,Z7528,Z1210⟩,⟨(R u72 Z2075 72),(R Z5527 u91 91),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2818,(R (R Z6176 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z502,(R (R Z4158 u39 39) u103 103),Z7084,Z502⟩,⟨(R u29 Z1475 29),Z5028,(R Z7674 u88 88),(R u29 Z1475 29)⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨Z3019,(R (R Z6326 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4403,(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5164,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,(R Z6488 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z6773,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4608,(R (R Z7449 u16 16) u80 80),(R u93 Z1083 93)⟩,⟨Z1868,Z5439,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z6052,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z4062,Z6863,Z291⟩,⟨Z1328,Z4936,(R Z7576 u88 88),Z1328⟩,⟨(R Z2158 u46 46),Z5552,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2846,Z6216,Z2846,Z2846⟩⟩,⟨⟨Z536,Z4203,(R Z7176 u88 88),Z536⟩,⟨(R u93 Z1497 93),Z5059,Z7707,(R u93 Z1497 93)⟩,⟨Z2270,(R Z5674 u91 91),Z2270,Z2270⟩,⟨(R u124 Z3087 124),Z6378,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4451,(R Z7332 u88 88),(R Z745 u16 16)⟩,⟨Z1755,Z5211,Z1755,Z1755⟩,⟨(R (R Z2484 u80 80) u128 128),Z5810,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3454,Z6536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z6794 u88 88),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z4646 u39 39) u103 103),(R (R Z7470 u16 16) u80 80),(R Z1143 u88 88)⟩,⟨(R Z1946 u46 46),Z5467,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2708 113),Z6086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4091 u39 39) u103 103),(R (R Z6941 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1355,Z4975,Z7624,Z1355⟩,⟨Z2185,Z5580,Z2185,Z2185⟩,⟨Z2869,Z6260,Z2869,Z2869⟩⟩,⟨⟨Z568,Z4235,(R (R Z7200 u16 16) u80 80),Z568⟩,⟨(R u93 Z1529 93),Z5101,Z7746,(R u93 Z1529 93)⟩,⟨(R u124 Z2288 124),(R (R Z5709 u39 39) u103 103),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6420,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4510 u91 91),Z7371,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),Z5246,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z5853,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,Z6576,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z6644,(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z4539,(R (R Z7417 u16 16) u80 80),(R u20 Z990 20)⟩,⟨Z1833,(R (R Z5277 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z5988,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z182,Z3830,(R Z6825 u88 88),Z182⟩,⟨Z1193,Z4696,(R Z7506 u88 88),Z1193⟩,⟨Z2047,Z5499,Z2047,Z2047⟩,⟨(R Z2782 u126 126),Z6140,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z486,Z4138,Z7055,Z486⟩,⟨(R u20 Z1421 20),Z5006,(R Z7656 u88 88),(R u20 Z1421 20)⟩,⟨Z2224,Z5620,Z2224,Z2224⟩,⟨(R Z2970 u60 60),(R (R Z6308 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z605,Z4342,(R (R Z7293 u16 16) u80 80),Z605⟩,⟨(R u93 Z1594 93),(R (R Z5140 u39 39) u103 103),Z7798,(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z5739,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R Z6464 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R (R Z6749 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),Z4576,(R (R Z7435 u16 16) u80 80),(R u20 Z1006 20)⟩,⟨Z1855,Z5422,Z1855,Z1855⟩,⟨(R u49 Z2589 49),Z6020,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3878,Z6846,(R u72 Z275 72)⟩,⟨Z1254,Z4920,Z7546,Z1254⟩,⟨(R u109 Z2110 109),Z5535,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R Z6186 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z506,Z4163,Z7092,Z506⟩,⟨(R u93 Z1485 93),(R (R Z5032 u39 39) u103 103),Z7688,(R u93 Z1485 93)⟩,⟨Z2247,Z5649,Z2247,Z2247⟩,⟨(R u124 Z3026 124),(R (R Z6334 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z671,(R Z4424 u91 91),Z7313,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5168 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z5774,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z6500,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R (R Z6781 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z4623 u39 39) u103 103),(R (R Z7454 u16 16) u80 80),Z1102⟩,⟨(R Z1894 u39 39),(R Z5448 u91 91),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2649 u60 60),Z6060,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4074 u91 91),Z6869,(R (R Z323 u8 8) u39 39)⟩,⟨Z1333,Z4957,Z7583,Z1333⟩,⟨Z2164,Z5558,Z2164,Z2164⟩,⟨Z2850,(R (R Z6234 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z545,Z4210,(R (R Z7188 u16 16) u80 80),Z545⟩,⟨(R u29 Z1501 29),(R (R Z5065 u39 39) u103 103),Z7723,(R u29 Z1501 29)⟩,⟨(R u124 Z2274 124),(R (R (R Z5681 u39 39) u91 91) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),Z6390,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z750,(R Z4470 u91 91),(R Z7339 u88 88),Z750⟩,⟨Z1761,Z5218,Z1761,Z1761⟩,⟨(R u49 Z2490 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z6544,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,Z6801,(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z4652,(R (R Z7477 u16 16) u80 80),(R Z1147 u88 88)⟩,⟨Z1951,(R (R Z5473 u39 39) u103 103),Z1951,Z1951⟩,⟨(R u113 Z2726 113),Z6094,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4096,Z6952,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1359,Z4981,(R Z7637 u88 88),Z1359⟩,⟨Z2189,(R Z5593 u91 91),Z2189,Z2189⟩,⟨(R (R Z2888 u88 88) u128 128),Z6270,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z575,Z4251,Z7216,Z575⟩,⟨(R Z1552 u126 126),Z5109,Z7751,(R Z1552 u126 126)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z5717 u39 39) u103 103),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R Z3258 u128 128),Z6428,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z926,Z4518,(R (R (R Z7399 u16 16) u80 80) u88 88),Z926⟩,⟨(R Z1817 u103 103),(R (R (R Z5250 u39 39) u91 91) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z5954,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z6586,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z6658,(R u65 Z23 65)⟩,⟨(R u20 Z994 20),Z4552,(R (R Z7421 u16 16) u80 80),(R u20 Z994 20)⟩,⟨Z1837,(R (R Z5285 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z5996,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,Z6831,(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z4720,Z7515,(R Z1198 u88 88)⟩,⟨Z2067,(R (R Z5513 u39 39) u103 103),Z2067,Z2067⟩,⟨(R Z2786 u126 126),Z6152,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z492,(R Z4143 u91 91),(R (R Z7069 u16 16) u80 80),Z492⟩,⟨(R u20 Z1430 20),(R (R Z5013 u39 39) u103 103),(R Z7662 u88 88),(R u20 Z1430 20)⟩,⟨Z2232,(R (R Z5626 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u124 Z2986 124),(R (R Z6313 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4356,(R (R Z7297 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u64 Z1624 64),Z5144,Z7808,(R u64 Z1624 64)⟩,⟨(R u109 Z2362 109),Z5749,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,(R Z6472 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z6761,(R u1 Z42 1)⟩,⟨(R u20 Z1013 20),(R (R Z4590 u39 39) u103 103),(R (R Z7439 u16 16) u80 80),(R u20 Z1013 20)⟩,⟨Z1859,Z5427,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6032,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,(R (R Z3942 u39 39) u103 103),Z6851,Z282⟩,⟨(R u93 Z1287 93),(R Z4925 u91 91),(R Z7567 u88 88),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),Z6194,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z510,Z4168,(R Z7109 u88 88),Z510⟩,⟨(R u93 Z1489 93),Z5038,Z7692,(R u93 Z1489 93)⟩,⟨Z2255,(R Z5656 u91 91),Z2255,Z2255⟩,⟨(R u124 Z3033 124),Z6350,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4431,(R Z7320 u88 88),(R (R Z695 u16 16) u46 46)⟩,⟨Z1712,Z5174,Z1712,Z1712⟩,⟨Z2435,Z5785,Z2435,Z2435⟩,⟨Z3413,Z6510,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R (R Z6785 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z4628 u39 39) u103 103),(R (R Z7459 u16 16) u80 80),Z1114⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨(R u124 Z2665 124),Z6068,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4079,Z6887,(R u72 Z332 72)⟩,⟨Z1345,Z4962,Z7592,Z1345⟩,⟨Z2175,(R (R Z5562 u39 39) u103 103),Z2175,Z2175⟩,⟨(R u64 Z2854 64),Z6244,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4216,(R (R Z7192 u16 16) u80 80),(R Z559 u91 91)⟩,⟨(R u29 Z1505 29),Z5072,Z7735,(R u29 Z1505 29)⟩,⟨Z2279,(R Z5688 u91 91),Z2279,Z2279⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6404 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4486 u91 91),Z7348,(R Z773 u80 80)⟩,⟨Z1774,(R (R Z5227 u39 39) u103 103),Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z6552,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,Z6808,(R u65 Z128 65)⟩,⟨Z1152,Z4658,(R (R Z7483 u16 16) u80 80),Z1152⟩,⟨Z1967,Z5477,Z1967,Z1967⟩,⟨(R u62 Z2748 62),(R (R Z6112 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4102,(R Z6971 u88 88),(R u65 Z440 65)⟩,⟨Z1380,Z4986,(R Z7641 u88 88),Z1380⟩,⟨Z2199,(R (R Z5600 u39 39) u103 103),Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u128 128),Z6280,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z585,Z4318,(R Z7231 u88 88),Z585⟩,⟨(R u29 Z1556 29),(R Z5115 u91 91),Z7769,(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),Z5721,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z6436,Z3263,Z3263⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4522 u39 39) u103 103),(R (R Z7403 u16 16) u80 80),(R Z931 u84 84)⟩,⟨Z1821,Z5259,Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z5962,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,Z6596,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z6666,(R u65 Z27 65)⟩,⟨(R u20 Z998 20),(R (R Z4558 u39 39) u103 103),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u20 Z998 20)⟩,⟨Z1846,(R (R Z5291 u39 39) u103 103),Z1846,Z1846⟩,⟨Z2574,Z6004,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z6836,(R u65 Z233 65)⟩,⟨Z1203,Z4908,Z7522,Z1203⟩,⟨(R u72 Z2071 72),(R Z5521 u91 91),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2809,Z6162,Z2809,Z2809⟩⟩,⟨⟨Z498,Z4148,(R (R Z7075 u16 16) u80 80),Z498⟩,⟨(R u124 Z1458 124),Z5020,(R Z7669 u88 88),(R u124 Z1458 124)⟩,⟨Z2238,Z5632,Z2238,Z2238⟩,⟨(R Z2997 u126 126),(R (R Z6320 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4386,(R (R Z7301 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5156,Z7833,(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z5760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R Z6480 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z6769,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4595,(R (R Z7445 u16 16) u80 80),(R u93 Z1070 93)⟩,⟨Z1863,Z5434,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4052,Z6857,(R u72 Z287 72)⟩,⟨Z1316,(R (R Z4929 u39 39) u103 103),(R Z7571 u88 88),Z1316⟩,⟨Z2151,Z5545,Z2151,Z2151⟩,⟨(R u64 Z2842 64),Z6206,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z519,Z4188,Z7154,Z519⟩,⟨(R u93 Z1493 93),Z5047,Z7700,(R u93 Z1493 93)⟩,⟨(R Z2265 u60 60),(R (R (R Z5664 u39 39) u91 91) u103 103),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3080 124),Z6362,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4439 u39 39) u103 103),Z7325,(R Z719 u80 80)⟩,⟨Z1736,Z5186,Z1736,Z1736⟩,⟨Z2466,Z5798,Z2466,Z2466⟩,⟨Z3433,Z6520,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R (R Z6789 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1128,(R (R Z4633 u39 39) u103 103),(R (R Z7464 u16 16) u80 80),Z1128⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨(R Z2677 u84 84),Z6078,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z383 72),Z4084,(R (R Z6937 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1349,Z4970,Z7613,Z1349⟩,⟨Z2180,Z5572,Z2180,Z2180⟩,⟨(R u64 Z2858 64),Z6252,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z563 u91 91),Z4226,(R (R Z7196 u16 16) u80 80),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5093,Z7741,(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2284 124),(R Z5697 u91 91),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6412,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4492 u91 91),Z7356,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z5237,Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5839,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z6564,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z6813,Z141⟩,⟨Z1160,Z4672,Z7490,Z1160⟩,⟨Z1973,(R (R Z5483 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2757,(R Z6122 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z455,Z4118,Z6983,Z455⟩,⟨Z1384,(R Z4992 u91 91),(R Z7646 u88 88),Z1384⟩,⟨Z2212,Z5604,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4328,Z7240,(R Z590 u16 16)⟩,⟨(R u29 Z1566 29),Z5121,Z7776,(R u29 Z1566 29)⟩,⟨(R u109 Z2320 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3272 64),Z6444,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z936,Z4527,(R (R Z7407 u16 16) u80 80),Z936⟩,⟨Z1825,Z5263,Z1825,Z1825⟩,⟨(R u49 Z2525 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z6610,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34552 ok34552)
