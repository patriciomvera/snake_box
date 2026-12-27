import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 123155772080156) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 1071941932995690510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047028777) (lf 1153035866970128452) (lf 7047028777) (lf 7047028777))) (node (node (lf 13355901063) (lf 3162487) (lf 13355901063) (lf 13355901063)) (node (lf 368681) (lf 109963377180726) (lf 368681) (lf 368681)) (node (lf 8707854109071898083468) (lf 13288562758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275)) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 7379472335485979164702) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1153029265873731592) (lf 118211661586583) (lf 118211661586583)) (lf 66528440393833)) (node (node (lf 1279055281468424212) (lf 98961281540148) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 17181098006) (lf 843877) (lf 843877)) (lf 3162371))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 3154468875) (lf 138549069316126) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 129756331606096) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864357) (lf 112163608428616) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 15570108443) (lf 5436465225) (lf 5436465225)) (lf 112434676557187076642734132)) (node (node (lf 12147925125) (lf 954849988058832926) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 918828887084204072) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844098957338) (lf 1153011673955860492) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 141303956283577)) (node (node (lf 12953313437) (lf 105558351306816) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 9150485886046581620800) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 127554355527716) (lf 1892515) (lf 1892515)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 882796796832153638) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 135256305746036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049477) (lf 12214255651) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996881045) (lf 123159530176596) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1108013062084804712) (lf 14295916691) (lf 14295916691)) (lf 134705544077493)) (node (node (lf 10671546515) (lf 112163272884264) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 100060793061416) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 17181032462) (lf 14832804045) (lf 14832804045)) (lf 141304224719085)) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 9127813128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733)) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1107986673805738040) (lf 114912724082829) (lf 114912724082829)) (lf 7449976937)) (node (node (lf 9961448981879698046982) (lf 14362001443) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730988573316399126) (lf 900805692213231644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 6789149491433807593480) (lf 121510330671253) (lf 121510330671253)) (lf 136905775538359)) (node (node (lf 1237129) (lf 1135001672419213347) (lf 1237129) (lf 1237129)) (node (lf 8389107757) (lf 1135023662652096552) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 6125057705276382412822) (lf 1827031) (lf 1827031)) (lf 16577847487)) (node (node (lf 88858040197222780681601030) (lf 1008923977362178134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 1062934733606715404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 127555697705016) (lf 7986798663) (lf 7986798663)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 882790749048438804) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 135253084520516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1188972292462395396) (lf 3342711) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 1098987171132375110) (lf 61028197556295) (lf 61028197556295)) (lf 2007157)) (node (node (lf 29139004465157) (lf 963877533110681628) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023607) (lf 9150359766565317345310) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455)) (lf 1693419988264583272)) (node (node (lf 103914386137229) (lf 1008913530995081268) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 7379517383576880857140) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 8707610890496253411364) (lf 843843) (lf 843843)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 12214255656) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 747687708499165220) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 17181573200) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 13690847308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 15838961772) (lf 6510223433) (lf 6510223433)) (lf 139104664576213)) (node (node (lf 117108525670533) (lf 1134993975838007326) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 810743593928343592) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 1153058410315284664)) (node (node (lf 1843357) (lf 963875879145463872) (lf 1843357) (lf 1843357)) (node (lf 1597507) (lf 85221547401228) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 17181212708) (lf 1990851) (lf 1990851)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 11543363628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1153055660864077932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907278172292) (lf 12886237248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 136353804124246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 140753461534830) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9150688575524852891828)) (node (node (lf 12282224791) (lf 136347495456808) (lf 12282224791) (lf 12282224791)) (node (lf 1466523) (lf 105558351282216) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 8707601874500905631764) (lf 14832738461) (lf 14832738461)) (lf 139104664527037)) (node (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 140747891343368) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 8707800042780114944038) (lf 16443613413) (lf 16443613413)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 138550143057966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 13154607172) (lf 114912724033677) (lf 114912724033677)) (lf 909417)) (node (node (lf 86871016292486) (lf 15033983072) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669479) (lf 1134992876326158364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 8560036922513145774088) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775440087)) (node (node (lf 1515657) (lf 900815587817930787) (lf 1515657) (lf 1515657)) (node (lf 12953559197) (lf 7084333445201925619756) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 8560027923010472411158) (lf 193520556818512) (lf 193520556818512)) (lf 140753462083774)) (node (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630151028807) (lf 140747891376140) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577798375) (lf 135252279214136) (lf 16577798375) (lf 16577798375)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 105563719991326) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9933119508) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 114362497499206) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1188989886728839174) (lf 3219847) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16308936883) (lf 109964048269376) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 13959913552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727597867061)) (node (node (lf 10182981059645083369476) (lf 107212987236382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 7896071241543333707806) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 134149546344456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693419988130267192)) (node (node (lf 10551960965571011592206) (lf 918834384642531382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 1116991671688085556) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 8560118002699601379364) (lf 1892581) (lf 1892581)) (lf 3416479))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 639016) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 11007123492) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8389501005) (lf 129757942218856) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957888523) (lf 1597480) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025331) (lf 136353133035596) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027423944) (lf 16375832692) (lf 14027423944) (lf 14027423944)) (lf 139104933028053)) (node (node (lf 1237015) (lf 107214061027368) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 819754091852234792) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 8781388847497343172622) (lf 1728715) (lf 1728715)) (lf 1024123)) (node (node (lf 319523) (lf 1116998268757762112) (lf 319523) (lf 319523)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1153051257985663012) (lf 7852597349) (lf 7852597349)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1107976778201088038) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 13690830883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 81372987424776) (lf 64327135158293) (lf 64327135158293)) (lf 66528440279127)) (node (node (lf 14429905047) (lf 878300894926897196) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 109956397858856) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 108861583835156) (lf 6510338135) (lf 6510338135)) (lf 1153060608667254972)) (node (node (lf 1026919682631049378) (lf 138546787237955) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 738675560435449868) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1071964473856475204) (lf 130306960629957) (lf 130306960629957)) (lf 893009)) (node (node (lf 783713206178758790) (lf 16912449571) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 9298023790048298139676) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 7231952413996934955016) (lf 1761367) (lf 1761367)) (lf 16577880247)) (node (node (lf 253979) (lf 918841538044854318) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 819749695416352812) (lf 16980091061) (lf 16980091061)) (node (lf 23623114832) (lf 108861718052886) (lf 23623114832) (lf 23623114832)) (lf 17249050817)) (node (node (lf 1035923583015338118) (lf 95667980976156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 747682759824424974) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1153049060304551992) (lf 16040911047) (lf 16040911047)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 116558836432926) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077023300) (lf 747682760361295894) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 130855172161606) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960357789828) (lf 3441021) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 117660629778496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1071971070926241872) (lf 1712209) (lf 1712209)) (lf 68727329169461)) (node (node (lf 117110136283283) (lf 819741998096760862) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 810742494416699432) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 81373255860236) (lf 778315) (lf 778315)) (lf 141303956300009)) (node (node (lf 10671546511) (lf 900825483422752832) (lf 10671546511) (lf 10671546511)) (node (lf 1564831) (lf 7527172407557188288576) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 108862657576996) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 16643981352) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249731208) (lf 1098968479434702884) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639757) (lf 17181769832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 13087637548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 15033172046) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 2097307) (lf 1728595) (lf 1728595)) (lf 136905641074869)) (node (node (lf 47832447049751) (lf 100060054863912) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 1116991671687872552) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 108861181181966) (lf 15101305045) (lf 15101305045)) (lf 1711436586065756268)) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 891797947497889800) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 105564793733166) (lf 7449468967) (lf 7449468967)) (node (lf 12248998395249496195084) (lf 936849887965347896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449731119)) (node (node (lf 43432789794827) (lf 639043) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 9297870667660967264284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650685304852) (lf 8560027915313891016712) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 113038991888536552793096246)) (node (node (lf 118209782210711) (lf 94568939372588) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 116553870327848) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 129752305074196) (lf 6376054815) (lf 6376054815)) (lf 17249001663)) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 891797947766325260) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 108863999754296) (lf 7047274567) (lf 7047274567)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 4362461225) (lf 123157382692916) (lf 4362461225) (lf 4362461225)) (node (lf 8117504253868195217548) (lf 140750642962500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395719213236274)) (node (node (lf 14161191059) (lf 107212853018652) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 864777994169024542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 8707691939896383438856) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577650871)) (node (node (lf 1269899) (lf 864790088998453300) (lf 1269899) (lf 1269899)) (node (lf 9298023808193998979228) (lf 7527172396562072010796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305041) (lf 129752439291926) (lf 15101305041) (lf 15101305041)) (lf 141304224751841)) (node (node (lf 31338833174565) (lf 109961632350236) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 936833944174329870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 136349911810076) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 738675560972320788) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 127556503011396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13356032135) (lf 3211639) (lf 13356032135) (lf 13356032135)) (node (lf 532525) (lf 112162400469046) (lf 532525) (lf 532525)) (node (lf 61028331806791) (lf 1044943975603830854) (lf 61028331806791) (lf 61028331806791)) (lf 16577880243)) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 7527046288075924013086) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 7674737322161552801800) (lf 135804116164759) (lf 135804116164759)) (lf 66528440393785)) (node (node (lf 1279055281468424204) (lf 954862082686738484) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228309039) (lf 7527136368864564609070) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 6789149506826970382372) (lf 942181) (lf 942181)) (lf 3187075))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 11543085096) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 1044920335768289302) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 130855843250256) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 117660831105059) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 13422411848) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 15570526312) (lf 6510223439) (lf 6510223439)) (lf 139104933028083)) (node (node (lf 14295408773) (lf 963857187447791646) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 954857684640038952) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (lf 136905641238713)) (node (node (lf 1581215) (lf 107215269249088) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9298059838636526469184) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 891803996086911014) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 17181868148) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479093893) (lf 12215148598) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 136353669906516) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1071986464089030764) (lf 16309215443) (lf 16309215443)) (lf 9298276040563618513108)) (node (node (lf 12282159251) (lf 116561319460904) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 963870381587218472) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1153055654555844622) (lf 16980353237) (lf 16980353237)) (lf 141304224719069)) (node (node (lf 88255274378863047984037892) (lf 963882483530252364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1044920334828765192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645)) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 117659421818926) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 140749837656120) (lf 130305886871749) (lf 130305886871749)) (lf 7449976913)) (node (node (lf 9961593105863866925062) (lf 14362001475) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669491) (lf 918820090991149084) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 7231871349203642138632) (lf 134704470204565) (lf 134704470204565)) (lf 16712130791)) (node (node (lf 1515671) (lf 1135001675037114412) (lf 1515671) (lf 1515671)) (node (lf 8389107741) (lf 1135024762163740712) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 6789140491931134230550) (lf 14967038111) (lf 14967038111)) (lf 140753999085790)) (node (node (lf 88859811084653856798556166) (lf 1117010363385823299) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 1071941932861472780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 129754720993336) (lf 7986798631) (lf 7986798631)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 95668115193886) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 891797948303196180) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 17181474884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1188989884648439812) (lf 3424633) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 1107994370387132486) (lf 43435743043599) (lf 43435743043599)) (lf 66528306159669)) (node (node (lf 46731190509573) (lf 1008913529384468508) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279136297) (lf 9297933719155262193694) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 1153035862943596552) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13872496543863466164280)) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 843811) (lf 9002758795676143108132) (lf 843811) (lf 843811)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 12885426216) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 828752501791981604) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8781695128555888640080) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 116561923440716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 15838699628) (lf 123709085556937) (lf 123709085556937)) (lf 139104664576181)) (node (node (lf 117110136348821) (lf 94568939094056) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998273120780468) (lf 864786790262095912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827027) (lf 17181016076) (lf 1827027) (lf 1827027)) (lf 1121531563521933496)) (node (node (lf 1843393) (lf 963877535526600768) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 90170356359204) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8707908128071660404772) (lf 1990819) (lf 1990819)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 116559775957036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 1062940781927301158) (lf 42336231399437) (lf 42336231399437)) (lf 1067481769849749676)) (node (node (lf 918820095354028164) (lf 12885450816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1108019659154571380) (lf 1744981) (lf 1744981)) (lf 9298262528114529304756)) (node (node (lf 14429708439) (lf 783720904101576748) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 954868679756480552) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 91269397528596) (lf 16980353181) (lf 16980353181)) (lf 1153060609204256988)) (node (node (lf 125906229502117) (lf 117653516173379) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 698136016963354636) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1153035864956862502) (lf 15906676933) (lf 15906676933)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 100067638165556) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960662733) (lf 13154345028) (lf 130306960662733) (lf 130306960662733)) (lf 909393)) (node (node (lf 95667109314694) (lf 16643981347) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 774704903049543708) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 8707610875103090622472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775440055)) (node (node (lf 101165137297544) (lf 900815593925050414) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980123837) (lf 783720898397323308) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 9076536757075279380502) (lf 193520556818512) (lf 193520556818512)) (lf 135255903944894)) (node (node (lf 127005875364007) (lf 86871887822876) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 698139315632504846) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 17181376568) (lf 15638257863) (lf 15638257863)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 109961766567966) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1044920335634071572) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 8560226107782356140102) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1188989886728839172) (lf 3375485) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 13959651408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528306044981)) (node (node (lf 10537312403) (lf 774708756708950046) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023593) (lf 9150449838557864919070) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553853078) (lf 135249057988616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956300021)) (node (node (lf 10551960982613777399830) (lf 954863182198366262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564855) (lf 7379562420672666271798) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 8707691955289546227748) (lf 1925349) (lf 1925349)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 14227767336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 1044925283906158628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389500973) (lf 130857453863016) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143932939) (lf 11543085091) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097868) (lf 16375570548) (lf 15034097868) (lf 15034097868)) (lf 139104933028021)) (node (node (lf 30238650327059) (lf 98960543219752) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 864790088797028392) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1153012773601722382) (lf 1728667) (lf 1728667)) (lf 1007731)) (node (node (lf 352291) (lf 1116999922857476160) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 747682759421771784) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7231952430489609371686) (lf 7047258181) (lf 7047258181)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 138550008840236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 140748629696550) (lf 59928820162573) (lf 59928820162573)) (lf 7449960527)) (node (node (lf 918828892453707908) (lf 13690830915) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 82472499068936) (lf 64327135043605) (lf 64327135043605)) (lf 66528440148023)) (node (node (lf 118208171532435) (lf 864785697394393132) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1117002666804314152) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 114359142055956) (lf 6510338127) (lf 6510338127)) (lf 1139544861982818492)) (node (node (lf 1026915284114751620) (lf 138551552344142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 747682759690207244) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 17181229094) (lf 15369543845) (lf 15369543845)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3359083) (lf 10134560903) (lf 10134560903)) (node (lf 3154485289) (lf 12080234548) (lf 3154485289) (lf 3154485289)) (node (lf 121509793800333) (lf 1098986071620747332) (lf 121509793800333) (lf 121509793800333)) (lf 860241)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 7674674271766769500168) (lf 47834326425623) (lf 47834326425623)) (lf 135805995245751)) (node (node (lf 1286299) (lf 95668451000366) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 9150404810258172526636) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 114359276273686) (lf 141302345490641) (lf 141302345490641)) (lf 17249018081)) (node (node (lf 1035927981061849222) (lf 98966515908636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 828747553117241358) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1153051259327840312) (lf 16040911015) (lf 16040911015)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 117658348077086) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614661) (lf 882790749182656534) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 134153707094086) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 1098992668690514000) (lf 53331750412365) (lf 53331750412365)) (lf 112434676557187077582389332)) (node (node (lf 10537312389) (lf 864777994370547742) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 819749693805658152) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 82472767504396) (lf 1007711) (lf 1007711)) (lf 141303956299961)) (node (node (lf 12819095695) (lf 918839882200670272) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 900825483825446976) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8560181053094384680996) (lf 1925351) (lf 1925351)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 16912449576) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 1107975678689460260) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 130857722298476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 16643981390) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 2097275) (lf 5839167571) (lf 5839167571)) (lf 139104664461525)) (node (node (lf 10256632915856606773254) (lf 105564055535656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 1135006070465789992) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 114358739402766) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347516)) (node (node (lf 1400995) (lf 112163272900684) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 936833943771676680) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8560118003799113007142) (lf 7852564549) (lf 7852564549)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 109962840309806) (lf 7449468943) (lf 7449468943)) (node (lf 12249124497688531386380) (lf 12349300792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16040943791)) (node (node (lf 25840603750407) (lf 1597518) (lf 25840603750407) (lf 25840603750407)) (node (lf 93694038668630720082395158) (lf 774704900767809564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 8707601867903835865096) (lf 134704470319301) (lf 134704470319301)) (lf 13798700558169410289718)) (node (node (lf 118209782145159) (lf 107213927071788) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 117653516173352) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 130851816718356) (lf 6375989279) (lf 6375989279)) (lf 17248936159)) (node (node (lf 30239724216359) (lf 1117009263874179139) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 936833944040112140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 114361557975096) (lf 7047274535) (lf 7047274535)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 385065) (lf 136351522422836) (lf 385065) (lf 385065)) (node (lf 8707800064226900869260) (lf 140750642700356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896691)) (node (node (lf 12013723795) (lf 774708756574732316) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1134993975837786142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1153022668803866632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 135805189939383)) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 130851950936086) (lf 17248821469) (lf 17248821469)) (lf 141304224751809)) (node (node (lf 22542605918217) (lf 10469621788) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 10403037198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 114362363281476) (lf 1908841) (lf 1908841)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 138548935098396) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 747682760227078164) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 129755526299716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 532521) (lf 12214452278) (lf 532521) (lf 532521)) (node (lf 44535523106831) (lf 1062958374113345606) (lf 44535523106831) (lf 44535523106831)) (lf 16309182643)) (node (node (lf 29139004465171) (lf 107212853329948) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 774706002561171486) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 108860778528776) (lf 135804653068487) (lf 135804653068487)) (lf 66528440295481)) (node (node (lf 10537312397) (lf 963869282075697204) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 9298023799943902789678) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 91270471270436) (lf 827459) (lf 827459)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 11677319208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1071941933532561430) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 134154378182736) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 15570264168) (lf 5436448841) (lf 5436448841)) (lf 136905641320661)) (node (node (lf 14295670933) (lf 1008913529518686238) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184565) (lf 1116987273641295912) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 108861046964236) (lf 1810643) (lf 1810643)) (lf 141303956185273)) (node (node (lf 1843359) (lf 954868679756505152) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 1135012667535769664) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 130852890460196) (lf 1925315) (lf 1925315)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 936839992360697894) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 17181884534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 13087719478) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 138552693194836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1099009161364930670) (lf 14430134419) (lf 14430134419)) (lf 9298276040563618513076)) (node (node (lf 14429642899) (lf 117660831105064) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 1135007169977434152) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 82473304375316) (lf 14832803997) (lf 14832803997)) (lf 141304224719037)) (node (node (lf 88255274414891845003001860) (lf 1117004870861127756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 1062934733338279944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 123156980039726) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 891820488761327684) (lf 112713566560397) (lf 112713566560397)) (lf 909421)) (node (node (lf 96217938911371) (lf 14362894422) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 85767141785628) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 7674593206973476683784) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712130775)) (node (node (lf 1220745) (lf 1135014320024813612) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 1135030259721961512) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 7231862349700968775702) (lf 1826975) (lf 1826975)) (lf 140753999085758)) (node (node (lf 88859811120682653817520134) (lf 1135024762163740739) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1098963530625744908) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 130854232637496) (lf 6912794663) (lf 6912794663)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 98966650126366) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 936833944576983060) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 1153049061109858372) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 140750777180230) (lf 52232104501263) (lf 52232104501263)) (lf 68727329415221)) (node (node (lf 46732801187861) (lf 1116999920441557020) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 864777995108745246) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 127552476479496) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988264583224)) (node (node (lf 8117414155484147122316) (lf 864791188510081078) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 7527172400960118521908) (lf 1581247) (lf 1581247)) (node (lf 942147) (lf 1153012775078117412) (lf 942147) (lf 942147)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 13422362664) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 882795697320525860) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501035) (lf 1153049061915164752) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 1335336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 15973179502) (lf 123159329734856) (lf 123159329734856)) (lf 134706483601589)) (node (node (lf 117110136283269) (lf 107213926793256) (lf 117110136283269) (lf 117110136283269)) (node (lf 499739) (lf 95662746484776) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 6125057700878335901710) (lf 1827019) (lf 1827019)) (lf 1153058410315186360)) (node (node (lf 123158188507292) (lf 1008911876090257472) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 130852286586990) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8781695104366632828964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 1071947981182058534) (lf 59928551710733) (lf 59928551710733)) (lf 1135037413930401964)) (node (node (lf 918828891447050372) (lf 13087801408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 136354475212896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 140753864188020) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040562678857908)) (node (node (lf 12282159239) (lf 878297596391964716) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 1116998268757737512) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9298167940976408625308) (lf 101165002326036) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153060609204256956)) (node (node (lf 125906229436549) (lf 117660831105102) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 698139315498287116) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 127554489745446) (lf 15906676901) (lf 15906676901)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 105565196386356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301325) (lf 1044942876092203076) (lf 121510062301325) (lf 121510062301325)) (lf 7315726417)) (node (node (lf 95668115988618) (lf 16643981379) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418967) (lf 7379562406379015110684) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 9002758780282980319240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775308983)) (node (node (lf 1269787) (lf 900815587818102830) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 810742496161595436) (lf 12685058221) (lf 12685058221)) (node (lf 23623114846) (lf 101165136543766) (lf 23623114846) (lf 23623114846)) (lf 17249050873)) (node (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 698140415144149006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 8707908139066776682552) (lf 15638257831) (lf 15638257831)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 112160789856286) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1071941933398343700) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 1153035867104346182) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 12885540928) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 1044949473161969744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528305913909)) (node (node (lf 12147925139) (lf 878296495940796446) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 9298023791147809767454) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 17180983304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775554793)) (node (node (lf 10551960982613777399822) (lf 963870381587324982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 9150485880549023481910) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1153022670682914852) (lf 1990885) (lf 1990885)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 14362001448) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1062939682415673380) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315497005) (lf 134155988795496) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957888517) (lf 11544059948) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573477) (lf 14227767374) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 16510050422) (lf 15034097864) (lf 15034097864)) (lf 136905641205973)) (node (node (lf 47830836371475) (lf 107214463729704) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 918833285130780712) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 101164599672846) (lf 1663131) (lf 1663131)) (lf 1007723)) (node (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 828747552714588168) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7305739406784581795878) (lf 7047258149) (lf 7047258149)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 882806692436803640) (lf 59928551661581) (lf 59928551661581)) (lf 7449960495)) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 7822131141761518780444) (lf 65424767508519) (lf 65424767508519)) (node (lf 1531287650685304900) (lf 6789140484234552836104) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 13798705064518622167126)) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 1135017065582231592) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1153035863748902932) (lf 6510338079) (lf 6510338079)) (lf 17249001711)) (node (node (lf 1026919682161262724) (lf 963886874261880899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 828747552983023628) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1153049059096592422) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 4362461229) (lf 116560312827956) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 1107993270875504708) (lf 130305886822541) (lf 130305886822541)) (lf 1657385143260479568)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 774706000279437342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 101164197019656) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975)) (node (node (lf 1302683) (lf 95662746656814) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 7379562415175108132908) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 1153035863883120662) (lf 15101321425) (lf 15101321425)) (lf 17249018049)) (node (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 882790748645785614) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 1153055657374416952) (lf 16577781959) (lf 16577781959)) (lf 3391797)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 891797948437413910) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 17181491270) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 136352327729216) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 1107999867945271376) (lf 5436465229) (lf 5436465229)) (lf 112434676557187077582389300)) (node (node (lf 12147990677) (lf 86866653634590) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297269) (lf 864785690750451752) (lf 136901614297269) (lf 136901614297269)) (node (lf 778267) (lf 7674584201973245181964) (lf 778267) (lf 778267)) (lf 136905775456441)) (node (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 7822320312737077985344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 8781541981979301953572) (lf 1990887) (lf 1990887)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 95669054717996) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 140748495478820) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 134156257230956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 13087653934) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 16912449614) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1062977065811017832) (lf 14430150867) (lf 14430150867)) (lf 139104664461493)) (node (node (lf 10256777031044682629126) (lf 105557613084712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 864791188308672552) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 127552879132686) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756220)) (node (node (lf 1466531) (lf 954875276826345539) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 9127026696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8707691956389057855526) (lf 7852564517) (lf 7852564517)) (lf 3211543))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1044936279022436408) (lf 114912724082885) (lf 114912724082885)) (lf 16040911023)) (node (node (lf 43432789794823) (lf 14227767363) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855654) (lf 783712100156768284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 9002749773083725561864) (lf 117112149942421) (lf 117112149942421)) (lf 16712130803)) (node (node (lf 7896026205551422750854) (lf 963864884029186092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 138546787237928) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 134150351650836) (lf 15101321431) (lf 15101321431)) (lf 17248936127)) (node (node (lf 30239724199943) (lf 1135023667417153620) (lf 30239724199943) (lf 30239724199943)) (node (lf 7822338331541218279556) (lf 10403020812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 8560226100085774745656) (lf 7449927751) (lf 7449927751)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 532527) (lf 138550545711156) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 936857584546742342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662547)) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 7674728314962298044424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9150697582724241866934)) (node (node (lf 10478020865789331144716) (lf 918833285130903604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 134150485868566) (lf 17248821457) (lf 17248821457)) (lf 141304224555201)) (node (node (lf 57727112241189) (lf 116558702215196) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 1044920335231418382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 8560226106682844512324) (lf 8121032777) (lf 8121032777)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 10603528222) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 828747553519894548) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 130855037943876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 1369129474180087848) (lf 116560447045686) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 61028331806735) (lf 1071965573368102982) (lf 61028331806735) (lf 61028331806735)) (lf 1108019665060905138)) (node (node (lf 46731190509587) (lf 954870333855924252) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 7822194193255813709854) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 114358336749576) (lf 122609976533143) (lf 122609976533143)) (lf 66528306077753)) (node (node (lf 14832345229) (lf 963877534721294388) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 963865983540903982) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 8560036937906308562980) (lf 827427) (lf 827427)) (lf 3219847))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 12080021544) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 140747891458070) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 135253889826896) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 138551887888456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 15838576667) (lf 6510223437) (lf 6510223437)) (lf 136905641320629)) (node (node (lf 99516339626117) (lf 1116979577060089886) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 1135001672419213352) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 114358605185036) (lf 1810635) (lf 1810635)) (lf 1153058410315284712)) (node (node (lf 1581213) (lf 954870336271843392) (lf 1581213) (lf 1581213)) (node (lf 1153027620231151800) (lf 9150548947436481200212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 135250937036836) (lf 1925283) (lf 1925283)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 11141341222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 8781713156148537688168) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1108016360619688046) (lf 16309182611) (lf 16309182611)) (lf 9298276040563618382004)) (node (node (lf 10671546503) (lf 123158389325864) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 900825483422728232) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 90169885884436) (lf 16980353229) (lf 16980353229)) (lf 141304224653533)) (node (node (lf 88255274414894044026257412) (lf 116553870327875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 1071941932593037320) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8560226090190170095654) (lf 15638241445) (lf 15638241445)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 136351119769646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 936856485035114564) (lf 130306155323589) (lf 130306155323589)) (lf 7449944145)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 1116978477548240924) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 91268592222216) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712130743)) (node (node (lf 1515669) (lf 864786796906020910) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 1135043453861691432) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 90170020102166) (lf 1843297) (lf 1843297)) (lf 140753998954686)) (node (node (lf 88859811120685952352403462) (lf 1135024766928781398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1107970729880502284) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 134152767569976) (lf 16040927463) (lf 16040927463)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 100066161770526) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 10403086356) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1153051260133146692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 13959299099) (lf 61028197523471) (lf 61028197523471)) (lf 68727597867093)) (node (node (lf 10182836931262867980292) (lf 1135014318951071772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 7822284265248361283614) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951382) (lf 129751499767816) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1693419988264484920)) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9150485879449511854132) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 101166076067876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 13690830888) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 891802896575283236) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742797) (lf 1153051260938453072) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 548904) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 15972917358) (lf 123159329734856) (lf 123159329734856)) (lf 139104933028069)) (node (node (lf 7822230220957683957892) (lf 95668450738216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 954858784151683112) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 90169483231246) (lf 1826971) (lf 1826971)) (lf 1153058410180968632)) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1153049058962374692) (lf 1876069) (lf 1876069)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 123156845821996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1098969578946330662) (lf 59928820162629) (lf 59928820162629)) (lf 1135037413527748780)) (node (node (lf 918828892453707914) (lf 13423370312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 138553498501216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 140753998405750) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 14429642887) (lf 810742501865848876) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 918844280247222312) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 1153060609204125884)) (node (node (lf 810742502000967812) (lf 136352529055822) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 698140415009931276) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 129753513033766) (lf 16443547845) (lf 16443547845)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 109963242962996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 1062957274601717828) (lf 130306155323533) (lf 130306155323533)) (lf 893033)) (node (node (lf 95668115988614) (lf 16644595832) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802505322663) (lf 864776895597117468) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653250196) (lf 1153012773199069192) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577880279)) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 9150395803058917769260) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 107762206408726) (lf 193520556818512) (lf 193520556818512)) (lf 17249050849)) (node (node (lf 1035927981531652258) (lf 94568469331996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 738675560569667598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 8781695115361749106744) (lf 16577847527) (lf 16577847527)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 10603839518) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 738675561106538518) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 127556637229126) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 16308920467) (lf 116561118134336) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929432590) (lf 1062963871671484496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329300533)) (node (node (lf 14295408787) (lf 810734798842003486) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242388008) (lf 783720896249823272) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 778323) (lf 1153049057083326472) (lf 778323) (lf 778323)) (lf 136905775554745)) (node (node (lf 86441664369572064459407374) (lf 1008913531129298998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564847) (lf 9298113876334496874550) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 15033172008) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747592) (lf 1071946881670430756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792233005) (lf 135255500439656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 11543273516) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 14362001486) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 16509788278) (lf 123159329734856) (lf 123159329734856)) (lf 136905641205941)) (node (node (lf 30238650327047) (lf 100059182333987) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 954862082686615592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999920077649821850) (lf 107761669537806) (lf 999920077649821850) (lf 999920077649821850)) (lf 2072701)) (node (node (lf 1351843) (lf 918844280247222307) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 7674674288259443916838) (lf 7315693637) (lf 7315693637)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 100067235512366) (lf 3154436111) (lf 3154436111)) (node (lf 12249124497688531386436) (lf 891813891691561016) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449927759)) (node (node (lf 25840603750411) (lf 639011) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 9150296715071022415900) (lf 65424767508503) (lf 65424767508503)) (node (lf 1531270608053633044) (lf 90169080578056) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 13798705064518622167094)) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 1135019264605519912) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 127553281785876) (lf 6376054863) (lf 6376054863)) (lf 17249001695)) (node (node (lf 8412526040113556504708) (lf 963886881576763476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 882790748511567884) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 107764488110136) (lf 7986815079) (lf 7986815079)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 385069) (lf 117659824472116) (lf 385069) (lf 385069)) (node (lf 8707854109071898132676) (lf 140750642249755) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913395)) (node (node (lf 12013707411) (lf 878288799225069596) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 819741997224230942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 8560117987306438590472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577781943)) (node (node (lf 1269907) (lf 107214061289518) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 9298023798844391161900) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 127553416003606) (lf 17248821471) (lf 17248821471)) (lf 17248821441)) (node (node (lf 2751782949) (lf 105563585773596) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 891797947900542990) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7674737355146901635140) (lf 16577781927) (lf 16577781927)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 936833944711200790) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 127557308317776) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 140751448268880) (lf 53331750412361) (lf 53331750412361)) (lf 112434676557187077582258228)) (node (node (lf 14295474325) (lf 107212987547678) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 900814488306286632) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 8707601870102859120652) (lf 680011) (lf 680011)) (lf 141303956283625)) (node (node (lf 1302685) (lf 105558351282211) (lf 1302685) (lf 1302685)) (node (lf 17248559295) (lf 8265042170506912530496) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 114360215797796) (lf 1892547) (lf 1892547)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 828753601303609382) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590605) (lf 17181802604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835723) (lf 12080930868) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 117661971955796) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1071984265065775208) (lf 16309199059) (lf 16309199059)) (lf 139104664330421)) (node (node (lf 10256777044238822162438) (lf 107215269134376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 900819985864507432) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 129751902421006) (lf 15101304989) (lf 15101304989)) (lf 1711436586065690684)) (node (node (lf 1351717) (lf 954875284275494988) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 10402988040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1153022670817132582) (lf 6778560549) (lf 6778560549)) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 11677581358) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 1071957876786708536) (lf 130306155323595) (lf 130306155323595)) (lf 131407344877742)) (node (node (lf 43433863667727) (lf 14228676692) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 819740897712603164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1153011673687425032) (lf 134705007206597) (lf 134705007206597)) (lf 136905775538391)) (node (node (lf 1237141) (lf 1008900885470511148) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 1117009263874179112) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 17181081620) (lf 1843423) (lf 1843423)) (lf 16577847519)) (node (node (lf 56628540203047) (lf 1008923970718318659) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 1044920335097200652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8781587028970692018232) (lf 7449927719) (lf 7449927719)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 4362444841) (lf 105565330604086) (lf 4362444841) (lf 4362444841)) (node (lf 8707854107422429315212) (lf 13288824902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662515)) (node (node (lf 14161436819) (lf 878300893853155356) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 7084324430306089467934) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 107761266884616) (lf 135804116164807) (lf 135804116164807)) (lf 2039929)) (node (node (lf 1279038238836817932) (lf 918841538447507508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592303) (lf 7379517380278345973806) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 135249997512726) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157563659344150720)) (node (node (lf 3825541159) (lf 117658213859356) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1062934733740933134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032745) (lf 9002947964452679057476) (lf 8121032745) (lf 8121032745)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p30025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14da7dac4ff0a6d3ece0c2804d01953ec62f6860c9f5f1b742d64fad8cfe0d327d5c2eb05de0d327d4c41d0c1d2226406888890d32244434858e83e706e40f94881911e22027d3c79f01153d8e2f5841d1ec53e9640e808a9e7f009406840938bc63cfa048c61d0c950006048800101253e8e17481f29f43187432f4f9f8bce197a7cec5c10c193e067c086469f3719ec3a086c29f331e0c3e94f29845e0d3240ecf2910393e5e0c4812e9f2b06c42f182d903c93e4e0d885e503c93e462f68ee89f1f225c42d856a9f1b095c0f14f8b84aa03c2442c05502d51f9e169870705461f9c4424f898dfa17bc77d4f8790ae1fb27c2c25903c53e0e3248f818b461b0a289c65b0b591446288852b0a253ac60418eb09eff12f42874f7d8cf6173c2d64f7b875601b420384f51ee63dd67ba813e9cbf0ecc72f4f79809a06147a44f7785b2221268ec035006234727bacf6b10513dce2f084f507dd1e9642b87a485f717d403b83fe85f30be41a082fa9edf1b0c148864e910b06c47b747b1910a1ec27b8cf31011d3dbe2ed806b03c90fe61da83f89edb06c407982d303ca04fc3f5c7eb1ed721d43df42cf80fa0ff2165c2cf06760b2a74ac0831d293da60a585630a1d3d9e08f854509d11b562c786d510d222444414f65884e3d8e2e2860a8d9b0e4c3b346c78dce137a327c6cd0b2a1b1a326c64f0b2619327b0c4ab0a7612027afc5d303ad137626e85369ebb028c0644f5b8cf61b12172c67b0b9e1b12171c2e505c60d327acc38f05e53d5e2d5802c9eab3d5470f423f9c46387c3308e20838706bc01d823f03853d5671287071bb53d4e05180cc83eb17dc0fa4f5187163aaa7a7c0eb0452028c1284f4d876614e429d83e290170cdc40c880a8ffb22343fe4f4b8496094c11480ca9e93028c0654f4782f205cc0654f45897e1a1a43ec89110f93d0e05180e89e8306ec114802c9e4f018c7934f3f85aa079279ec5e507db0eb41f64f3b9c821c1c6f4487f8fc621d443f4f39851a0d3279bc7031bc13cd619f834b04913cce0dc85f30b593cc6077879c9e5f0cfc29b4f2d9e5a29f43478a749e5b1a4434a8ac49e5702343efc7df1e5322443cf47f3910a1fca437c0ef10dd3c9e1d683ed011a208e411888f0f393b7600f8edc9e4b089c1334f23894628c2790c4d51e3f2264421c88d108522562f3860c8f2322543c88f1d90b615b2445c35507391e4e3c9888a87830eac1e04f1b911e208a78cc5290a6a11e278bc1af03853c5615a86c48e771cc439d4f1384ce197a788c5e70c153c3e1d585b308220f023ffc65f044e0d3233ec67d0a6d1f9e18a87e7111e1ffa786c6bf0e9d3c2e0a585630339034e2b283990ed1033e067801501a53c262a083c708f13c1e2b086f90ecd3c160b8838701be0652781c6bb0d5216b231bc3610c6e1cfa780c86110c6205277fc38d0abe1ddc3b385ef06d614f43a8861d1de93bee2af8efa9dfb150c35887529df71ddc77cc38d0ed113ee27d88490fa93bde2a387509deb1d3c3a8867b0b9216b2779c1b70092174415e81d48f0f01541ee478580221e1c3c24ef18c46111a200c08108013bbe36e87670a561a1a200c3b50a1217d42004eed872e1daa775c5c70c1d3ba60dc82e703e53b9e2da81c29dcb0c8439644df87261d9226dc4db09be14da771c56703593b862f681f29dbf170c3064edd804a03a276dc29506993b662a0847c9daf0a3417a4ed59bb6387c3828e2690033b1c400480390ea200a769c3b3036e015c0164ed1897a14da767c41d1d811ed644887b49d9b0d940d64ecb980214da764c5d300ae0f7a410c85710413b1e44887de9d8b06640764ec388423b062f58ebc815b05e40564ebf815203a21fdc3b507f53af61da83fc9d6f17c42fc82689d630ed475b47d19d621f4275dc7950fad1e6e3cd87d08e731cc439c4eb983ea17cc2fb876a9d6f17e41fe4eb58bee07ca759c1b903e93ac645088589d5f045c091802c9d5b168c3624eab844e09b2754c54109cd3a9e2a9849310771e6c41d4ea5876a1002751ce910add3a861da85f908013a7e0dc85f903e93a7629d84ab08f1207e40f87ab910a1eaa74dc8a110751ee643a87b89d3319ec36147f98a7611e23ccc7990ff13a5e448881c9d2b17e40f94e9390b2211e4508846907b1e0c42d47958f2a20f23cdc79b10b215ba748ce5b10b521263c988489d1f208442b87e49d1b0d9c73e4e8b8fee22343e44e8982ea05e4074473d8d220d7439e4e878c3a1922742c7f7111a226230ac22704d1184e30985910c293a0e3cb889c9d0302bc3158e7c90ef1e5443b4e6986be39a2738c35b1ce109c617e834704e139fe0dd81bd069939f6113824e9cf7110c29b4e7986ea19143a94e778e621cf273ac071013200540744e7380f203a2738c7310d221cf23f8ce6107391f1e4088783912e1f1a112c7830fe208923fac8970fe939be1db83b90a6d39b625d84d89cd7040c34484e89cd318cc39f4e67851a3996113836d069906060b781809cc70a0c5224e619cb6204272fc5cf07c103be44787e681db03b400e80ee902f1e6440b48678f06219c2c74e5d897a13a272dc8971129396603880e89caf203c72ac8a10fa11f6643187d89ca702bc12747cd86da092a3cbc7970f99394625185530add393e0b78355030139360b885550702064a725c44108ed) (ReplayFast.packedGroup 6 0x3682034c0691fc2096c7e950398ce6367a81bc28d058940d62fb81f0a0670a547a25031845e16b2271c4e307c540be12d8a5ea05b166c323502b83fe218a40fc5b7013a00f411e80b9103e0f026b1c52b09cd024e0498d9f1ac610946cc50298bce3e72813c53d0e9540962e583e2a04717c47524eb580d63ad2810c84d0f893b9e29c84e680cf019c7734f0f8a7611da77fc119020116c62d887070c09367601e8f0e9b3716ec1e14d6b84ae078a6b4c33905f921d643a80e29acb012c2e283de8c2317a438e86109ac719cc6d04d6189ea369a5a8ca7315760c3c54a4b41837217cc0f9802d11430a4c08048918b020f0243ac7b10f11024e6978d9f10ea22440498eff1b32121455142fb89ce14c423c40939b3e21d444888a11b3e21d4448816100ee0bec1ff8169012601946cb8da11b4e36145a08d8e812735a46b18d651ad635842d9806701252d062d980929123366c03b88911b2e10446d048759a5e2d4477f8b411b3e2a8c6ce85e710e92d4680d8b411b3e22865a8848511412d460b48b511ee6363a75cceb91b1d407e1038d849b3b121c2428d9ca03b138c72f501b80ee0fea5a0cb411a5d3bfe03b88909683406c03a807716823bfa80dceff203617b443a501b9dfe22445a0c16102d22d0280bc5e70c1d2d066cf90170b8a2d0480cc5e90c1d2d066b382f91681405e6c781ff1b092d066cc84851b4e361416c8b409ff315940ce4eff9b3e3fe403b8efea02b110c056500d985e14da138c38f04e13fe66cf83fb1dfd3e6e2e0860e9f2702942328ef09f1b019c12b85db03c536b6339866b1b593c3e2288f0e9f0f172c1ef4f7d8ee6184a7b9c2191b413b9e80985e504ae3b9a79bce5b10a534c624284831a613bfe6cc840b1b413b9e41687ef03c53ae610c81ff1b0d39a62f981f09b3736642028d96914319cc6cd48978f7200421ffc5f907fd22462f583fe8a2717bc28940938bb6024a447c1b91d7122361d9900c90f701747fc487980c23e32439c3b31ef921b60378f8690d70eb47b9486380de3e4a430c7011e6d215e0d78ee68c6f1cc431b48559dfe3bea0cac1710329071e0d781c6838b06bc0e2418382de060a0bec16f02f905fe0b7817e877f0eac1df43c587560f120cbc171032d064e0b88192832305c40c841e78362079a0f0c1b103c10fbe1d683ee83c706c40f148538e6239a239ec7310e791cfe398873e90331c4c7cd47db90321f6a3e7c8190f9d20264318808906f218c430480d90c620da3c7c80d0f1d1e3642b878c8f83215c3e0483590f220d2418c879106120be446882e8fef22343fb4807912e201a3c5c8970f1520ce44b88328cf3228433c461b9142186a426c8a110991fee45087fa8f5322443d44781911e1e0233cc87b0cf1186e439861a8b1f21b42c7485190d6163a290c8550a41213e4288520909b2134290480990a61482403c84f0a410cde40483368f17201c19b40118f1600423c4c78900211e063c080108f1b1e34008478f8f1e00427c1c7410b923e0a809c5e500de12141f650118be20fe27f0c0691fc10bee1da82fa859f0ed41674f5f836e3d7a0e1c5b903853cf60378f3c9e1705d47854ef1876e3bc2782c55b1e091e1e1d987869dd717b4775410182ee0402119c1bb046507c60dc81f083df06e40f74447876e111a0c6c1730319075e0db81d683ab06dc0ea41d1836e07420e9c1b703a507b60dc81ec87bb0ecc1ee43e387660f8a1ffc3b507fd0a660de829889930ee426441cf836e073a0cec1750339403e1b18e7687bf0ecc1ef43db87660f6a178c07f05e13fb62fa8fec9f2301fc7c84f0787263c1a74fc0831d3d3b261d98ec89cf3151c73c4d2d80d201bc696500d88d20f7a805c4bd0a1540260a0802c84a71ed4088424d849a0cf41295007883e3af2802c5f51d79400e03b8ebca00301dc7e2c5f11d793ee630e86469ef7172c7dc4e67871e399a3f7c80d0fdd3ad61038fc49113110c23e46d98cee13d416c86d890df03cc7bd47e78ac23bb23e1c2070fcd1b6609f86d911121f0a049c2070e0a024c437860485e306e41788eb49fff06e417485f703dd3e8e0dc8fa29083225c42044e1831e06b226ec4e109b90f0e1d583c283cb06c40f24fc58362176c7e24ffd86e20d320fac07f03720bc40fa4f9b8b923e6a7fdc033011d3e160d88f849ff3176c7c64ff780fa3a927c7c4d71f1e21027d1c5f71f453fd630f85369fe7020c7504ff18c3a1d043234fef9e6202227dac5051f690ff62f583b507f93fb61da80810a120ffa7b6c06b1ed93fae2a084e887fb100c1fe4fe99fa2183a43ac5c50c1d1eb644787ac900b228440283368f7f1efc43a87a29fcf0db41664f8d836208047c64fe58b8202427f1c2a309a604427f0c5dd091e0fb27efc5a30cbd3e4e1698f929fbb01ac2f18f6c9fb70ed42f5842507f93a560dc8e949fb31b6444487ee9dc31bb417c44ef83723b82275c4eb0a4a13ba7ebc6ed0a210f861d983e09fab0fb47e9c0e30f62209a7e8c5930cbd3f3e2f4860c9f9b14c4296850a9f970d1c1334fc9867a099a7e3c13f10361eee44787ba9f8b0b4c0f24fb9876601447dc40938362024a7e1c0f3027d3f060cc80e89f7f167c2d0802c9f0f0eb416c8f731f2620ae7c3882a9f7b1e7c0474fbb876a1704028841d1f7311d41ef4fb780be023a239c47308ca)) (q (ReplayFast.packedGroup 6 0xcfc1a5824f12ca00f45ff85290a6a11fc744891292af0e041ce495592aa114c2278bd692ab2f6c22a8c6692270d2c0bb834502f205d4133894d122a00b44ac8913197a255248ac17512b6255c48a8cbd81be2fd422a8bca992f31bc2158c85990a07dc1068bb2990b30a41008bb098df31bc1078203185131be61981f718912ffe19f834b049e25940bc8177076600b42d385a117d30d2c1a2865f178b3a24133403d867e0d2c127896502ee05e45f08c4b007a00b40db8c35047207dc495403d867e0d2c127896518962f840bc817507660ed46378c85007a17940378be9186a08e42df81f71e2e2f143ee4be98b2e074a5e2c0ef1ad6078c7c58bfe92cb14d40bb852902f206e401683b30b2e11fc4b28be1178a074c61a4bc5876631bc2cb85f30472255c2288c9717d232f48ad820d0c1e10b45e2515b847224b25f4c20f125925962948535076611fc8ae823b12ae45848ad85290a6a0ecc23f823b12ae45842cb833f0c6225945f451618476165c1d9833f0a5211543378c6d0c6231e44b2c965216a1d4a8aec5970766457411e895708aa074c616515f8cde31b28aec1d317a1456e3378bde929b05dc0bc894d129600b28acc23b17a13c362a183711e19455e2fc80832149074615e81d0a2ab02dc0c1515387720ed42865151893602dc0c187cb08b5453e2e585c909c945363f8873ea297188c29b415782a6055c01642c3897a139a0ebc2c303ad4526116826ca28f0ecc1db8476a28b1aac35e85aca28710e421885eb1d49450641e856ca27f20f42b7513d8b9e40741f080c381860632296c5310a5a143a89dc1951c271f442b64dfd9bfa34242048e129c1b104c2088d169a03380468084171c192e563988b94a2730ddc3a751198a96446289bcf6f058944d608e82ca83af17440eb5133872e44c6372826f8ac21d9a135c26f068609aa891c4bb10992e56404873e971f1be48914b89972a2e3c1848b88972b0c3c1808b94a25f047c27350ef861e43ba896c55f0ee644ae1cb8768a253396c7ef477d8a7a1df2893c5f703dd44962628100a247054417b50ed820643b23bec77d0ea1448634084c8a23f17340e8511d8dce1d9a88dc1d10ba217343a9511986ee1d42742c6991d09116e21e845aa22f157c3b5485183d23d623c6c78d10a144561ae86991ced43f629e83750abe1dbc1c987510ece1da431d90fca227089c888c39704d9443e6d382f8a21b0a3416448458b960f82404c80911391e663cc8844a21713a4884c53108f920364068456a20f10f422b4e8586ba3a1473b4197870a156409c86d3032e0b7c882c7fd0fa9440e2e783dea20317cc0f750ff80f609b287ec5ef1de943ee2608100a1f31f3c42250f78ab6037c0cb50f5849217340ea50f386c618ac39f50f1897a1432877c6950e1943b634482c8892b10f424a50eb80f600b2874cebb0929439e2fa83f8a1cb06fc12450e3815e18ac1274e859d0a0aaa870c3470495437e25e84e4a1bb1a3c73b4fdf8d1e403a7c4cf890bde3f7a86dc359016e4366086817ca1af1e4c44c47cb906a1f2a86ac5f520052036406889ca1a717440e850d1888e14da867c2490456191a866c4e51f0f01547c350cb8b921b142d18646a193171c0e850c781020fea862c5bf0075430e2e390c18092074a7d4c5c51f51200683d82a1100142fe2e190b4a17b0174044505fa126417a85dc5e503c53ff636486c3051a3ff285cc0f7053139a603d8e68a16f00d479590a0a127424c3f250b58bce1c7c30650b38abe1d9a84ac07d1f89181684a86049b37134c6cd484f892a1e544274da780f6369a858c09d03c242be07090ad82661e1243dc79d01de21ea855c59d1fbd42a602781d2a133174c84c47df841a16f415280890fbe0712844c0532111429e33f82989f2f01347cb50a58ba6015c82450a383e2399c0f94ee980fe3ba2850c5b50075427e2e9805707c53bc60528ef08c4b08e451142338c4a08ca84ec5a30b261b2284dc03100ba023284cc05707c1425e047879f1d8e00ea7e9cfd30389223620d888ca12b21c4849c7a500013f0603c8fc0a03b015480e488d80a22232848c3c3078212ec847c45b106a213a846c5c520d53e162ef8f84a11706147ae50898b8e421e15d81d4a10b177c43c507b854241ea841c5c30e3e182a840c7a5011141fe224907d8b7e0f02836c5eb20d941ee2de81c4a0f3177401884831e4d41de09282c8a0eb110431450738bd6183a838c28d05ed200640083149fa73f4c088506f811a3cc40f1506d88420b3a835c41d07bd41a62fc81f0a0cf0fb4411c823011541963c090638f4e02e2830c40500cd00ee01d82391e2d417e020829f038941762e881d4a0b70a341c782f6a0b3148c287505786da39f282ac1251cb9414e0a28100a0a3012403a904aa09f171c0e9504d90020c5a825c5ed0b8e41260f981f103aa399c0e950478ba60752822c343049d1e263d58788a087012c2148098a083174c0e94fdb80ee3f6a81fc0771d8140f603b842501313f4e3dc87e29d67012c21580988903176c10481e288f711ec29384809cd309942f98eb29b4f09947344d619ac2359a697c0f30275024e0498d2e9b4b1a8c2d640939fa605840498d9f090a36946b38ab709ea369c3388da31b521c648144da59b3e19ac6d2503b87120e9a81cc56d100f201c42d4fd3a072) (ReplayFast.packedGroup 6 0x19342cd8b2b0e9e2eec7c3c7250c192f961418a5897772cac5df8be517763d925f2cb2b1776001c595817902ee170432585a50b4e00b4017881f177e3e1c2018be518613e1e00385c10c96166c3074be588423e1c000879f1d8e41ec63990c517c92cae0bc817501d22caa7c3cf6517aa315c62a8c2b00c616fc84b4f65841a085c6154b2b800e1704325859b177e1c7c1a5834504da2cac100821703e218343918c3e96570d2c38f834504da001c32687410b82192c2cd833f03e218347898723162e0e9c1418b2a903f1704294853308ce109c7c383db0c9619342cd881f1ec92fa613681f097770cfc1a490c91226014c164471f800e187438f8bbb0b82192485a8be8a2b300d40188bd0a16b179c29783450c1a07cc850c76d22392fa62f38be89f7f08348624bbb8bae328a0ebc05303ad1c7e2eb8ca3000e0cfc1a582490a5e0d145dd8fbf0ece14cc2f3833f0696092400385cd036e18741a4871f0d0e16b4849c775210322c414288cc9f7f179c2e6860c9777179c003833f069609242e6860d0bce001c30e833f069609242e6817902ee3b4c29a8173068a14a40ba87190e3a1c541d3874f0c8e183c74e81ac97732efc390cc69081231fa2ebc007069605dc19f81790bae1c845dd8bb91da609246644bb988063f145dc8d1d882a31a25dccbb9080e2eda5ddcbbf02f205dc2eb8bbb1da61c84201821b082e103c5ed8d1d1b3e31f485090950fca2fe43d290bc97772eec20a841718cd2eee5dd8411176d33363348c708baf175c390c669195918163348c868baf001c5df8ccd1f7e42040bc81771da631a42d9821b0bf631fc7e287550e4232d462d85d70e0a1812840c61d0b9a06dc297834518fe0ed42f885ad1d4a1bbc3b34fbf999a05e40bb8ed318d22efc7df8ccd17ba086c0188063011a1e7c74b83e502f205dc76985fb0b660f042248435197215f42564ccd999a2f727f8cbd71993172c6644ccd977e33346184fbf8ce632427abc2551ad5333e3348c98999b086c85b866900c201746568c471f162fea034c09d091e01a2665c20f21412dee1e5802c8e43001c2e681b70c3a05dc29483490a6605e461c8435005a17c402985ad0eaa139c343872116f53326233809098c7318c2f985ef18a1318e66385f71899318603183ee989f317c630875518c5206640c8cc519961d5466648198b9220646638ff1199d20662e4867b103233246298c4b8c3a3cca61cc3b3076a10d261ac5cb12b53016411886a96f71d041a5833f1f06193c0e48248964f05dc0bc85a91ead256e23383de92ab05dc0bc8fbe903f1ac427445b9a126070a1ffc451148d001e0038ca8807b0b4418a86ff0c19001e01e833f0696093c29a852917ba08f4003804b08fe16e440f83ff085a457a40fc23d08aa291a2dcc529009614d423f85b917b91f860b482c48b73012c11e84b107ff25545234287813a02e2003cbbf000e2f7201dc06302f205d4078826517a608042f28964800f30d401e802f000e00ec143806307fe19bc5fe8d6b04aa099462482010bca078c4b287e908123b1c63681c300ae30ca1ffc063005e19bc1ff8c6d00ae30cc10681c321021f921ffc409103d0a1e143866f19050a1e2f88ebd0806106c1438e890cde2ff2143c81f22bd00ee00386710cde3252003cc35007a00bc14385b9041a00ec3f287a5164e256c10685b900761f943d287e10f5608f40178b7b08060224003805d0172114c1ff4b7b841a16e401d87e50f4a1f843d5823d212e426c00380b908a625545fc8c7d083a4252593c287007a3b0c10685b900761f943d2802f18fe256e03180888fe731fc2068c9087ff2fe484a8c7c850f0a1c11e8087067e0d2c12783ff190a288a1ffc23d186a00f419f834b049e14d40bb85290a6605e476980530b8e432423f83ff0fe607443a984ed12b608046208c05189e11542698b7a92b72c843188b268fe708f461f8c550402256a1ffc23d067e0d2417f821707fd0a1e11e8c35007a0cfc1a5824f0a6a05dc294834902f2312c17f8217050e3b4c02985c7219211fc1ffc2c9164242d422a8c78850f179c0f8825503e6369c10b82ff047a0cfc1a48bef07fe30f404e87a1217e30e43f982c7164a0a1c1878b189f1705e40ba8cc384ca03c261cc6ff042e08f401782d107fe1e7c3d187a9100602e422a8c2d00aa300c18a82a3187a1c7c61c4c4b986a179c19f834b049e05dc0bc8da703e630c476985c721921834775831d08062fcc62a881f88aa207a61ac66519592f862aa913a87ff000401785350a5e14a429984030112018c02f900d182e05441ff495b88aa2c824a6c0f11d9524562f681f0807b0cfc1a5824f122600f419f834b049e05dc1a2817912b6245413481b9005a2f8445c491597c205dc0bc894d122a330c12c8c4b037200b42cf81f0922b25340bc817501e205dc0bc8f13037200b41d9891497c330d48ac8be092b700f419f834b049e14d40bb83450a5205e423f83b3005a06e41348d6b1e26253461a895b17c130d611c823d18693c4e789825b04ae3132789c5350a5e14a42998bf104b23b2a6b5c17902ea03c265ecc4104ae2fd24adcbd317962f4412b823b1299244e0bb817912b500f601e833f0696093c0bb8179122608ec11e895b17a12ffe1a583451e2525960bc817501e20954837495b83a606dc2cb802c9227))) (q (q (ReplayFast.packedGroup 6 0x1c2eb80f10b820cfc29485870baa17742f285e117c62f4c5f3861d03721d5432388db1de9161e0319066877f175c38f878901e200ec22883bf0892001c2e0866b18e231e430e86470eda40a21dfc1d700621c7c01d84490bae1e240788007069605dc19f81791da609247f2866b094a30dc643820d00c63c9c2c0909683af00ec22485d70e3e1e240788007069605dc19f8179175e11445db8ed304923f945e341d183fe2ed201dcbbf0e3e1e243f9871f0bae1e24078817702f207445ec803b040208345e989b717a100ee031817702f2075c5e88ed3122a2f5c046879f1d2e0f04335858117c63c9c242803b1795075e03180070b820d2c19f81bf006a0924046879f0f3a3a5c78d907d17ae19ac5f1861d1fca19242c38bd3202617944b28bca83a31c7c0e881d7041a0cfc1a581bf049205dc0bc892b164224b458f8b7b1e31075e018871f0bae1e2407880070a6a0d2c19f852f0a5214cc0eb8249201a018c1df821710462b721dfc0630062170483c808d186e1e7430e8fe51e36192478c85871039075e38f85d70f1203c429a81770a5205e4769847903ae05e40bb8ed3137205e40bb8ed304020efc62141d78062018c41185350e3e14a40bc81771da611e40e885d70f1203c400381d7042e14d438f852908f21e244dc41d780c605e40bb8ed30062075c4a08ae3129a3cf41f68891188125362978345090612144a690290e4a1c743b3494d8a6a0d2c29783450a5214cc0bc817504d22532571c17902ee26de76983be9283018c7d243bf88623baa0ebc06302f205dc769803118aa075c1008c3f1f4e3a5c3d483c1050e16045f983ed1b4e120c62f41d782f205dc7698c55036e05cc0468b2115c625043cf802d1d2e014c0e483bf180e043459a41d180621c7c00385d70f1203c42e0853502ee14a40bc8235047226dc3cf879d1d2e3c6c0eb8add1da611e47f2817902ee3b4c3358c710866317c6cd81d119892b7629a852f0a5214cc8068c2b00c620747c88fa3182e21ac61d481d80c6321440e41d7936e1e7478d879f047208d4018871f000e175c3c480f10b82085c56e8af320f2075c61b861d1fca192478c8587103b30a480985e512ca2fba2c3c3b30bce05dc19f8529069214cc0bc81b91e6600b41e58c5d0c15075e83c83ad1d2e08d4018853502ee05cc29481791da611e47f28c710782161c2dd8cc503ae207460a4af39d2e08e411a853502ee05cc2948179185e3b4c23c8c6507560f042c385bb1912075c605881d95c602c440e4add842e1c7c3c4853502ee14a40bc8063185e3b4c23c89b988622d3a4dbc71f0bae1e2407889b700c6018402f8c43183a3e4462b8217000126de018808a886730dc62f9089182903c629a817702e614a40bc8bdf178632546418031081a0eb40318add01e208e461981b71da611e42198c6d15e626dc4dc80b1005a014c6098fa7103b3a5c3c28107077d03c65ef8bc3192a320c56e8063081a00c429a817702e614a40bc80f1186606dc7698479086631b45798b79137200b402981c918262e34086808b103a0efa078cadd00c61034018817902ea083483c808d212e32fc3cf85810f520a1c5fe896501e209946244add80c61034018817702f211446368ed31866083484b8581093a3c9a3c4c71f0bae3ea464a87890cd632fa3c4c71f0bae3ea45e18c9517be14d4294878908f231b4209845108722a823c4c0070c3a175c7d48bdf02f205dc1da8add037200b41a5833f0b963b4c1248c33035e08e4325805518262f0c5ef802f02e611241e583d5212a2ff452589ef116e017404e8287020e1e227d4cadd0e3e001c7d48feea2b71a8c3434fa98b820ed430e8f330bf214d429483490a663a547d490290dc211e434386a30c8d43260dc8722a10b31a42098c909fdf1c7c648866b19593d5e0a8816a9d9f11e43254bc78cd62f1a56ecadd177d1c8e2e083490a66187481485ad0e461c743434add95ba08046234add95ba2f72597c08d1e623e1256ecadd07fa2cba6b5c66b18cd2fae0308fef1f092cbe38f8add0bd6001c2e083b50a6a0d2c19f8529069214cc597847917d618743258647049206dc2d6902918bb1a8c34387190e9d2fae0188c4700c202343ce80ef1f0a32b25ddcc45188230a4228823916f12cbe7678adc965317ac7d44add8e3e175c1a58177067e05e45ef8bc3192a31241008add18da3b4c124862518652b76030820100621144209808d0f3e1e7474b80ef0782160443c81e31eae2ff240fc21718b91c7e2eb8ca3177e1c7c1a2852f103e24c62f4876a903f2eec744834b0e3e0d14136817902ee0cfc40f82491da624540db80070b8205cc29485331ad607c47898931005a072402984e7218a08040308add16520234597879d021a03bc60a908517d543165e98c4d188601a45f849319e2624c44bb8201189a310c2478bf09ad710843074bbb82f205dc19f834b103e092476980070b82100c8398720965709a46b54915806200dc5eb481f8e3e0d2c1a2881f1d1209b240fc71f000e207c5df8b2b177635ac48a8f1314b63b043904bbb800e207c29a834b068a3a74744826d17762f965f2827d216b09dc5214be597ca28f25ddc34b068a09b45dd89151e253ab67568648977705cc297834514ca28f44f88a5f1ca2216c72d885314d21dc43b44b2b800e170419f85290c96) (ReplayFast.packedGroup 6 0x162c58c808b089231b42018ec8903f086c40f48218b822ec40db8bbb000e008c41085e912e618747d7902892e723f45df89731792085c62f4bc991fa2ec45dd8bbf12e6001c49680831856301c03d8bd7091e2f22615c21718ad301e2018eea97af085c5f94bc98bba23f45d88bbb177e25cc5e48031000e016c8334bc9842e2f524b9c8210b82011a410c82111fa2ec45dd8bbf000e01fc0b1892c904320841a2852f0bce1daa410cbb11776001c00985c103aa23f45df8bc917ae2084306831d12e62f9e1a5834500f609b40f74bc98b822ec45dd80070026075401188fd177e06dc1a58345069214cc17b8f9d125a01ec0f7826d0c3a16b43538686925b08044964bbb809e2eea5d8c8fd190a17b45f38bb104162ed45eb8bc897cf23f4642820d1eca17b461e8bd78b823e1a5e6c34b068a3ffc87f8fa2978f2f345e38bc2979b2f3462481fb18652f36104821518512f1e5d981fd17612eee2e6824703a523f60b48c5b177601d4003820b11fa30c25ddc1ff188d2ede13d8a62975f004c0228006974f11bc7a348fd848e23f25c6c17702f216942d3802c970f13d45c34b7b8bde197a5bcc25516f112360318037011a3c9c3cf879d091a122c74b8f1b212231822dec5bd054a3f4a5bcc0ef03c50786100825705a642f479881e096d728fc05b8a70965b01442348f4696570d2c19f817302f2032c067804f04952c6620483ec962f011404c4af382ee05e40dc808300592b8e2df80431e563c5a56ec53502e614a40bc80cf0192014423b43bf82ee05e41df4a5d8f3a095c0d887ad01de078c0f080e10b1204cc3c049b984ae29724dbcc991f0a31124bbc3630e7d25ce1008c5292e3395c1ce44878906121c2428c8692df020c83444838a6a14bc294853317f23b2c2418bf692b705cc0ba81ac929b080410d8c48929705d45038535069614bc1a285290a6609b45188a2501be2fe47658f130906020c5fb494186460e9a496c217187d244e2f487190c19225e3aa8ef49043008401185e70e45207644b81108fcb1d5428747e18be23e8238fc6e50a1503c601981671799011e38e8fce807717947b64007800e00ec07885a1008d18966348ca3080e31fa2d0c5cb009610a44ad40478b42011c0db81b918de22b2023c71f067e0d2c01d87e50092092440e80470fc218945e647e18a6614a402384e700921f8411c8bdc8fc30cfc0b9834916462b6c08687e1163120760248c308e3f00ec3f280490e3e0864107816918551f9638f803b02ee05e401688b1043205a462d471f99461686078803b000e14bc1a285c1085a183c1ffc5e7126103c601d80070a6a14a407881b9125a11e41ff85f30fca1c7c64a85a103e51c7e01d80f1037224b43f28c6707fe17cc00381770a5e14a4299817903e61c7c2e6804903aa00b41da8c7d1162086462c8fa31dd23bcc15d831d193a307c28a8c9b181a13b427a870109a62e9a38fc7e517b603c401d81b9125a14d4294847906960cfc0b982491b3e083c38f47e58ce6001c07885350a5200ec0dc892d08f20ffc2f981f31946168630e852f068a170481490a10c8d161e3348be287ff1f941ff8c990cd232521ffc03b01e20d2c1a2817902ea0ffc02489550b410ffe01d80f10fca161c29a8529037224b423c834b067e092441083ff1ad631c22c3c23511fa20742c348fd8092244a410c67317bd207640e8bdf0cce2f8a40ec2390cd630da3f2c0f106960d140bc81750bda16860f880e904d9161e5ed82391b3d03c674480f083af14d429785290a662f6411c900c81e30cfc1a58587049203c401d8007068a099c40e85a11e26175463788230472224466587e51042075c6ce8cbc83af012c0eb489197fa095c62448239852095c5f745d58c3a3e7a2d0c81d068a0d2c13385d5067e161c124803b02e6208c2d0894b11fa08e405b8c2f12de401c78c482381e220741a2834b04ce175419f8587049200ec49688910806208c6378b17047230b42088c32904714d429785290a6628947608822925b05dc0bc83b3009600b2448c81d0696175419f8587049200ec29a81730a5e14a429984790e3e31bc44884251047208c621489198de14d429785290a663b045dd882383ee403240ec3450696099c2c38bd317962f440fb825714491e263b6874e8bab161c078834b068a3a2413385d517a62f2c5e881f7090a095c59645d5868a0d2c74482670a6a175419f8587049203c401d8529103a208c23c8789112208e41ff4891985234b45f785e5090a027412b8fd490470d141a58267103a05dc0bc804b12aa00b42d388230cbe3c4a411c96b192e24ba40ec17702f210143c4804b12aa00b42d3865f1e26252c4b982391a611e266168bf5188208e4242825716d51c7e4f68a2f016e288a2ebc34b068a2caa2eac5a5067e0d2c2c38249000e165c29a852907663b3a2c3c0f10076001c29a834b02ee0d142948179036e3b4c024847912aa00b42c38e8904ce17542eb8fa11e25175e4b8897708a212145fa45d597a62f2c242825712ed161e1da8bd918ca114446a43bf836e012401641d782ee05e4495892d005903c67448c4517b600ec1a58177067e0d140bc826717f2095c45e88bb005a01241248d9f047228f201dc71f192200ec0eb83bf093a03c21dfc17702f24564769891481e3075c3c483bf17b2103438f803b0892)) (q (ReplayFast.packedGroup 6 0xed42408af300a23332240c06902da19cc04380e1006632a424085b1199d120662085b300c2120404645b18b962232240cf130901038665480330026016c041807d01c21ebc0468c4110f62fd2043c67302da01a40198ca9069605cc1a28179010e16c4009805b00fa099c070846f0fc2034411a8247011a2b8c411848081c3038462245b1810e05b465485b10b6b0d2c1a28bc50fc103860708bf88b63021c01985b31e2616c402e808d09031e7407784810f41021e034816d076a2bcc0268c0f006605b41da8af300d2013c3398ca900021e7c74b8ec7010e366c2da8033195230c4658809190ae172411a80908b6b020c1a583450b6609b44b745b381aa16c633485350a5e14a42998e891d95095e0ba8f4284732eec616416d80d208e40b6802f006e00d43398ca902e605e412c80d1048e30c20b6c67302da00cc654825700c602343cf8e970b62021e224808704b116c60198063011a1e7c7638ca902e605e40688235048e215c618425799522e9c63e416d99521874019801302da095c22485b11d2e021c339825882db013c0288013015e00cc29a852f0a5214cc11a85b11d2e3b1c42b900d02da30b22d8cfbd0b0f05e40ba806300c201746218cc317ed095e027804d00a202bc01982570f3e000212bc03319523b1c12b8c09185a16d40e2864b054a172463942579d2e32a40b68c0b1b3632242e4864a82db16cc1d5803302da018c2ec808d1e4e1e7478d83ef0b0e1ccc39a8bab035e219a11cc06904ae18140578033195205b40b9817900c61764793808d0f3e1e7474b8ec71e360fbc3348bad0b62161c638823908ea215c3d4c23501a1161e2ab85b30ce6161c1e045b1975a155c057816d00a2013c6388c370b6641f43398587887a4242246c2471b3d0966237847518cd095e654802f006e00d4334823982e605e46388c3708ea075e12380d081c321ec0464069800e01a403d80e10f4200cc003806900f60384654825703ae08e412c80310b0d0966003805b006602343ce80ef090209646564239800e016c5ef8c49197e00c459740e184ae32a407081d7929a23f40eb8c8281c301a4654861d000e01e403d825700b600cc070823917b2310c60e8031011a1e7407784811eee09545bd8c8a847300cc003805b04ae01a403d8079195218740708bdd006605d4018808d0f3a03bc78d82391832120412a80ec847332a430e886b0472120412a8b7b196908e6628875518a503866418bdf1892308c01885e510da0234660879d16f22dea034c25701c201a411c8c8284b7225c2978345069214cc34387410ecd08e65fb803317b232a40eb909b0f3a03bc7c68c430f3e1ea4018809d0b9a001c010801300460d2429986050c3a17cc79981d503a608d405c84490c8e123464641d7882e31f4201841504b63192034c0e1000e016c0198069081e176411c8bdd00620234793879f0f3a1e9474b87a91e3621c42d881d70cd230020ebc07f17da194433981d68b63001c03f8ca90b9a00840098023069214cc04e8485091e075c612861d0be63ccc0ea81d3046a02e42248647184e12368a287550d0d075e02d81d9195217340108023067e14a44358c63091a16c46568c69196a187423381d68b63326464e8755193d12360ec8c630bb232a42e6801300460d2429985b307820f0c22484cb091a313c0ea82bd0b621a1c6258cc68b630084011833f0a522f343aa861d1dea191a246c033195216c440c4239847200c45ee423997f6103c003805b006602343ce80ef00663e3462340878b660f02034c00700b600cc5ef8bfd006223f4046879d01de01a4611807f1892179443c406997fa2f7c00380e104ae021c09880851952004c47e8069197e17cc02d85cd0042008c11c823503a508e6654861d013a00c4019833f0a5202343cf879d0f523c6c05c886b089233040ebc8970c8d038612b800700b600cc654834b068a05d479a9159129a02343cf879d1d8e3c6c0eb83ad0f62095413381e904da01fc0708c3317be2ff461181af212e08e404e87850b022bd409a83ee81c30eb4003805b00664564046879d0f5a3c6c79a85d907de12345f78bd1182e02740708135027224dc3c0448d800e016c2da80330bb232a40b690b70ce62ea45e5848d1fe22f6a0ebcc8303ae215c617494d9e6a23f46418417082a31f46328cc90c0923f62078ca2904f2fbc7f08c369043123c79347b180663cd4512827714451ebe20d8c348f4331243348c4c81e32fe460f8bdb188a03c4018809d14b903c6046909b01e1095e003834500fa0d2c04182670066095c15dcf1314490a1e751873e84b7119c7644257868a001c03e834b0106099c3f08ca881c717c432f408b988a095c5fc403399522084071894d050e2eec00380831042038c14385cd1776001c00981d3046a207c0ea82bd0576253403d807f00b6008c1a5852f068a14cc10d8c8318262f7c6118bfd00661e840458bcd04da32fc28a8cc104b62e1a3d0c09d1906173419f8529069214cc2478485197e325430e8f330d0e1d543a786470892119c05c87210f523e9a143c21b041a30ca071c8fd177d022e30e8821069214cc4a685f3103e3ba410d820d19062ff46118c33075a018c2e68bbb000e2f7c01180130062027479981d503a60aec15e823518261a1c0798fff04aa038c3d787b10f521e1441387a1050e) (ReplayFast.packedGroup 6 0x99c30587e11e2625ac016805b01022e9c1a2834b04ce3c4c4b4896d069202343cf879d01de1eb40438f8517a62fc460c8c5303de1c941798b7e810f14d429785290a662f8c6268ecb2162309201ec52f007a14a429a8533195201a4000802f011e31940438bd900c600cc003805b011a1e7c7638fbf201a1e8c401879d01de17041f68c871f0a310c2f681d517ce183414d82d1063a1bfc18a8c56810f2e9c654402f807a034463e808701a200f4654806901e2078c5dd8c2f0bda06e400085c1006618740178c65076611d42d680e10c8d00be017805b0b0d078e0788ca91776034401e8c4300c203c40008ca9006630bc01781e318c900be01a808d0f3e3a5c0b9817915c600bc83e40d181e2096412b83b500022bcc068806100ba2fc2068c345076a0004579834b04ce05e40bb8259005a06dc5c680f100d232a47dd85eb0066197c068425981e201a46548fbb076a0004579803306960d1402d807d04ce075c5dd80d083af17ac7d040d181a219ac63389b7006e3dc2068c17302f230dc638803515c6023411a879f01a23a5c83f40f1884e00cc000803d000e03c412c805b0042008c65480690b822f64018808d0f3a03bc219807b18863e14643861d0bce075a219c34b068a2fdc1f68c87090e09b481744278066000401e800701e2096402d8023195201a42e0834b068a17ac579808100fa41ac1338915011a1e7c240842717a62f3c5e581e117a9109e1a4834505e605d42138c4118322fc41d58451013a234450a90ad1505109e2378427183610cc5f64481800e0084011803319521c8c4a5446f98aa2fcc219c4511371109e1a2834905fe0b4c0f082f317ea114454140f180b6008c63e8bdb15e6020403e8031188a307c0788bf903c2316212ccf19000e00840118001195201a42e0834b068a109c21985eb15e601f41338a5b1e2618742d682591ec510ce003803d00d232a412d8086884f3c6401e800100d232a420e83ed010f19ac643403d807a00c45ee8ca9000200f401a8037010e30b40f1c4751e8d075e32384270b59021e5dd8ca880c700d401b817302f2023c48a8c2d08de075a01ec001195200f45d38433007a018c1f28001006632a40438bbb090202343ce8f1b104e078c24184871fc232620f1c063006602343cf8e97195205cc0bc8f2703c6177411a80d1089211d483e8c70890305d41fec07b1e85021e1a5834502ea09a407683fd07ca3c9c2418487010e3112219c03d195201a42e080330c3a179c21986470c9211242378475046a091c2408ca908ea11bc2f3861d00c600cc32f8255091a09945718c6717ea1214518448d995211d40198063011a2b8c3ce8c4101de42ea240c0631b3e30b4046879f0f3a3a5c07783c10b023c9c242865f17de095413290bb185110ce6548001007a05cc0bc80cb0c8a0322070c5e70c3a16a42d580e0884f1874070403d995201a4000803d07db001c01085c10bce008c30e85ad069214cc81483ed0d0e1a9c35181d51e6a19221f6c0210b82179c011861d1f5d07be04e90ae807b018c019808d0f46200c3ce8f1b01de1e7c00383ad000232a403485c10a6a0d2c29783450a5214cc213826d07da17b403f84810b02162c2ee8be31d96309484b809d104e1e140ea80f303de0a6c01e843289033c9c656848f17f5109e031808d0f3a03bc003807b195a3e1462343fd8bba179462643ed87ca431478990ba84b7008401185c10c3a179c2d6860b04b314bc1a283490a661b743b390830d0d08e61e08e8f1e2d023e2138c34805f11243d44001802601a41a58345000217b4017808f17d1078e3cf879d1d8e3c6c1f685810bba3c5c61b408f80263a22017c069000217b40098007003632a42e0861d04723cca000c08f0002004c0038019003632a403485c100660964009800700a231046218409005e31342eb85dd10422fc2047c0010026001c0288069006632a40ec80610e42096c2eb8f13011e1e740778f8503c61794643408f805e023a12dc013000e006400d85c104b318742f385ad047305b430e80190036038619f852904b5021e03081d9011a1e740778f1b1f0a26dc8098c868003004c00380691952000407080610bd6013c0268051005e0064009801b195217040199085010e08e4601808d15c61e7c3ce82351d2e03bc83e8f8508923f9460a423980a24214030804f005e00cc6548ffb0f3e1e7474b80ef1f0a08e41e08c31195a112457182351fc908e60278ca90b7e30dc00c801b0b820cfc294861d0b5a096c0b6c647018a1922043d08500c200cc6548c09185a3fec5f587df0f3a31c463980ef0c3a16b433d8c750bc621e44b28bf4800301a40098ec300d2004c003804f010e311c0288033000205b46348c3118b616fc82f416d8a66004c2f5801b195214bc0b64001810e00020b6cf9121922f342878ea08003004c003804f009a300c0288c090b7e30340178069006632a4000879f1d2e3b1c83e8f17089208d47f28013000e01343358c1481c317ac2108f9a810f004c1fe8069995201a404384031ef634746514091836e013c0164087994601a4654817302f205b43398087005e00dc01a8259047203442d8848c810f19cc0b680691952021c07084810b6a03846548259076a00cc5798f8b00a201340278bf5181230b402e808d0f3e1f7c763809118e51206034816d010e)))) (q (q (q (ReplayFast.packedGroup 6 0x7245fe4c2f8ee20e9a616c36d0d7a19043a6408b8a2201d40454c2b842e086c1008dba985307fc6714c2786c606025eac4c30dbe1a9c4db471b81a6207438d877e97870db45ea4bb59a2e083c66f481f903e2f0c10c8bb4984b14cc297850c9847101c6814c1f851a0bca435c07310d5304e0578c1297b30d8c5ec4c1d84860d323abc6fd0eae43c2498c895126218325fccbf919dd306e30688950bd21d9260cc4c90a6d305e159834c982b040c0b54c138f2e16c217ac28d0dce0bd25ebc36317ad303e0e581e0981b44048938764981701d481a4c0984da099c2f98c0780ea07ca170d10505c1300e3c1817e84c30e5c1304c018dce09625ffc3951cc92ff606082489033151440c4bfb88a61cfa0f6d1271d3e07b403f851097f3337c0fe8d1697ef150488541f58aca0e640fa4bf586ae39da5f9c6f90ed51c861b6872105892fc632e8eec84c3197432d896c84730e3c0ba814904720d3413080e097df39bc77a4bed872e19741348ae38bee20720fac1f515c620725f5c34304a12fa60ae816a97cf3ac42884be3829e0fcc2884bdf8a4a14c423f4bdd82c203840d64bdb837a25ca5ecc73f1d0616c25ebce5b0f060db423885b10e7e0d1c8714bd5823a25a25e9c22b06992f460a39008979f01c404c4969818e25a25e6c1cb17971adc1654bc9828243ea5e2c1311efd2ec625e8f66975f02bc76c4bad82ee0a3c7324bab86c62eac0c049b981ce26e2093c1c902420b2a061c12701852eae741900e975301dc0b54ba783923d225c7c1cb04a12e1e03f81f096ff1b0c1644b798d121c3242bc54110ad2cbe16584fb09d52c6630e824a911f0db41a382b3049107d60fa888f00f60382579c5911fa12b8e734888f00fe067252ec347067a0d2c48a49b981ca00b24dbc2910d0d1f9e37287e692e70a3c016496d86da399473f82910b5925ae2a083c70efa13924b4c549031925965dd82cc8fc31bdc3f0494d84d2234413646819dda14dc2fa868109fe1bf24a5c3970dee1bc448a493780a210e248ace7f20620d3247ec4fb0869234603d81f2843f087c128489782c60382448c291069922362ca85910df921ee39082cc90f30d3473f822b0b59208e1b6882290e301441f1486d8d0216b2435c07101c1219e21c842f00ee3a9242bc3c708ed209e12c8b7b01a5208e1258821855e0d3240ec56507321daa40cc12b03191fce32e85ac8fc31bc42d647df845641d23d8c37d0fe11ebe40b839c8f5b403c081868909d51ea61c081948f47196c83a47a186e6031c73e479f82721e762ac81928efb14c423b47358c621cfa399c12509d51c8e1e384ea8dc316b437081eb05e91c861a382508dd70acc12846e18dc21bac2d644858a8e1212382c20117d51b361ab914c8cf30d7c8a844338b9e10ca312c393171d186e25e912e8c0b126c22d45d78e6619e22dac7350c3508960d982248b670d7c8aa41ef86e207ba2d8c363030516ae021907c8b4301bc85d45878b8e075215bcf3b0e021c146f3408f856e023a046c5cf011916061da8af289f7015c82044e386d61df2247c54b227112362158d64890f015c7af448588ce117479787508907129c2b744819d923dec124412982520632238c3630f06396c0c090ed201d11be2af86cc88670f6c2a4913c884f15442b643ed97ba14da18ac4fb03250aee2b283990ed60c840a4910f01c1096e04e8039103909662b283990ecd095e21e8520847305241c882f283df1acc3a641e384d209b405190ea83c30db487082c683af0d5c86e419b8dca1ca20c4c6451ded03de2ad87670ec60dec32890e9032903c63718fae81c30e647fc40d188c611c429b409383360e5c0764091809a062479f8f96811f03dc853408d80aa138a045c5f703e501a603a85f72149019e0bb81790121018e2e48f80807b1ac43a74001800200f45df405b98fe31a42028c90807b2ebc019817702f2022c01e81b9116200b201ec08b000e05d47a1808b000e2ebc654806902f20d2c0bb834504ce00f441188bb117a00b201ec033007a100c6548baf0116001c5d38f47089211d40bc8173019208d4033805b084a018c636408b812a00f6019803d000e0d1403a834b00e2099c512808d00ee32a44488a2d0c4a1684045840b18fd023601e8007006632a412d800700e20d1403a834b04ce0aea01ecbaf195214bc2998ba700d23dec046895500ee01d403880730a1a024c03386250bce00f2033c17902e6032411a8f47089200cc02d8066811b32a45d78f7b011a026202dc5bf00b502365d78f47195205e40b980c90c7a2e9c03b807500e22ffc01e408782c2143a034c17302f2091c064406798ca319c620806717e9018e3398c6680b7010c11c403d806600f429a852f0a5214cc6268c711932321c8308eca807b3c4c1a5834504d2016a017c0430b7e3c5a000cca9000200bc01e80690e42023c3f9405b82ea03b452f84870906123c63e403d800201a40198ca906960d141da8af3007a001c03e826703ae252c1da800115e6311c0198069005e0ed40008af3007a001c040807d19520d141a5826703ae018c2e085eb0806182c043805b0a5e14cc046871d0a1e0fe2046cc2103c2316a043cbf117d6300201ec02f080632a47bd9085195200045d3402f800232a403485c100660d2c0bb834502f200bc031803d076a17ac579842120da) (ReplayFast.packedGroup 6 0x13a28aac35f030145461b88752858f0d0419c82c6819b009400b80cca29b07dc1068ce4a23b06dc88e4ba786da092c5d3824e9177152c3a94273916a09cc45d4b77868e0a344a6428f86c62dda08cc017051e0464631481986de206289ec1c900b1438606581c921c21a7a77fc4c11dfd44ee260815ca1530a448545139882a37ea88fc05107c144168828e030812385a88ec1bb0495443e8828cff2217101c6825105881e10546fc50ada15a281a829c62b00011efe2629052827b1efc09e50ff86e205cc2a5834d05621d4a876c151183d43ae2e185c7058d43a6100821b1b99438e2e283e09bd335b46f482d91b7143663698d7ea0cf015c8334cf786e245143a94c2b985633dc101821919c133de6158ce903fe33da864c54708ed43161478291183142f685e8ce703ee335a85ec20d0402361285dc13120f106462aa879b032142de146839305e53bfe1478efea16b17348605053851e414a858c5551c260642857c2f104d542b6504827f142142a63568f4483a70b2c164836d03a521e61b68878a14b210426a50a189861bbc287509b8f0616ca84bce111c3e103c68350918b960f6a438c5cb10e142260908058a10b04e483c507f80ee41f602480988fa31f440c950798aaa384c0c9506d80922f3a410c2b9104141ae0cc816aa0d341a483581fd042a339a835ccd704123612834cda11a1a07ec6e6506786da014402a887aa0c33fc4508505f86da072c2e1824b03c20d1c0b382cca08f05a41655035851e40d2820c5cd059540d608a8100a063052c286407980f201ec60f502f8f3e29fa4b9ce7f12e60d32814c5550add404e1858de0a01b42d452c50098b3a1644361407180f201c40b54ffb9416284413c8a069ff3075c1ab87f09fe3282413a8a0a9fdf15bc7f0c7d103293f562aa838122753f4e164867b16ff1e345bf4fd1906e15c27e7c35306ae294a7dfc37d150d13de2a884f69f7b16a42cf86fc9f77007c009812e98a70e646294d6b8a8635aa62bc17518ae06727d7c5431e061d3a6fad0d31be93cce34a8f32829b05340f482f89f53047c0c64fa78b823a1a30dc5450c35315e07d834c85db0e640b983771cfe315a07dc2ed01f5311600a8c449f4b005400980e890db39bc43685369f471904357874c9f3f10d425a4f9b93722dea629c1751cfe314a7cbc31f074d03ee07d8f918d060a6216fc38505bd3e361ad90d89f17150c272496986e625a23f5c7eb03cd04a62a28373018204a27c3c1fd1a113e16869911f0e993e061458f329ef70dac01e42ab86a20aaa7bbc3570e7d3dc61ae873a83130dd40c44f6586ea1a8c3a74f5f86ea0d3279fcfeb0a623c4a66fccdf03013c4e2a0847f1e2611f279ec2490c3a3cee2e686469e670d6c7994f358b9e3ff210fc1bf043d3cce6588ccc9e6302fc1284f2b9cf219143aa86f50fbe3c0a793c0a9088d2fbe1cc81751cfe2fbc3a84f1b804a007c0754f178dca3dfa789c3c709692fbe31d8bee9de70b942744eeb8df23dfa76cc0c504913b4e34284c505313b4619483a69d9f0e3c30a4ecb898e1a1a756c025002e032a6b2c181201e040c6b24ea1999a3a0c88a47af997e1eba01ec543007932c60868cb09d17011406542f785260bda742c30f07393a062b18f7e9cd336940784e57880612d26d2c5471b49379e0a480e09b4b18fc357874a97e70e4c5f94d9d8a8e3bdc3a786390c7e36922c7c68b0d26163a6cdc10d0d2a0aaa6b5c6b10e9530063b68c00988b004c0754391872231126b2c6891cb932fe1b18cbe814f098c053478f820a04243c74d318b923ab215dc6e7057534762e68d1c9a5b07a41334587844e39f4125804f0b0d347602481d49a07013c0ea46b58b8e0932352c6b50d4a1fca677c5c30d95338e0c08d9519bf0a948074ccf8d6a1cba666c35b021a0602665c10d1d0933261be839c998f0d8c3c18e5b198d1e7e1c2879e998f16c4740873e998b1e0c0c04cc380ae411a153c7c90fee0a9a65fc7831cb60604151900e85bf04e42ac82df220a064a65ec38b074d32c674582aa995b093c125804f20b932a6107820d19ed1a861dc83b309c91a7e027804d0589160e35085830d3d1fce32d87f2993f0b2402982c6993b06146274c9b803a004c0664c9986e21afc2a18752825b0f540968ea8992f150423f853109d932566318049058916ae20185aa991b16743064c8b840e33ba644c3f1086d02f611680bd2029321e60d8c858b8e170c1654c838b46166c37e4c7d897a31d61e38ea898e717243244c718bee1bf2637c1bb037209a2636c5610ed531961b788190256313a1fec26d07fa09a2631c2c50f1a074a630c0711e85317e25e8541078e139262ecc5900fe099a62cc26d04ce17cc0f9478986e21acc3c442338a823b42053c0a70465315e2a5817322322fbc30e80d298ab1acc3b6848e98a7151c77b863917dd030e2a4836f018531462628536989f1e3485482c48fb30e4c88e478d858a174416443378c621cea0efc7d9066d07760ef81dd0f1931362b1819c98931b9c17b4c479cc2403a622c56302b20672621c6f920e131063d98110987f0a343124c3d8a46139a61dc5651cdd1f1e3e3839c986f1b4c25d83158ab20c5261ac355030530ce038807504cd21460a6885097df096406985650bde2fba60ec36d055e3072618c3e3213e01441244bfd86da)) (q (ReplayFast.packedGroup 6 0x25dc057862b08fe1464268884d089a26ec1da83b31c1637e4244875b1c0d14661db83b30a9e451c2918dff0ade216c72d89770c561e0c2d880af08fe1eb428c89be9bff451c63388e8938b0ed41dc85510aa61c7c4e6446ba28e319c474846b0b6216a63c1885b0ae111ae057846b228e319c47488cf0e6e165c1db85a907663f444e2917913763c243618dff139145e68a38c6711d211ac0578fd1138a0ecc1b185530ade216c72d897721ba18ac23d89cf8f5a26fa4e2c3b3138a273c23d85530c5640c62b78e9112ed3f468a38c670a3223a2235c46b228e319c47483b5077216c43c1885b0ade153c2aa85510aa623be48f9031139911ae8a38c6711d211ac05788ef1fa2235428cc36317461cd4318851910193f461db8f1311b63f4446f51758d1e45d2235d1470e6e16942cb862b12ee191c44e846b106e15bc2a785550aa639bc0ba891e9fa31a3c2a9917498f33f4444e4c6798ce15f42bc8c7898cf0ecc7008c6722ad37fe3478dfe9fdf12ac7f75147a28e233a7f7c53b1fdd451e24c914722f23fbc29d88e8a2f3235424e88daa2af15dc2bd8e6ea28f12641d991470ada216c3c18e5b210e454e2d88977015e18ac23d88d4a28f12641d983b50862153c8a385530aa227328a3c16122a5421e1b187831cb62fec2d8507d8946129c4dd47ad8f06396c3d68c26a0f7158c818506f9d0625da826c7831cb6309c269900e98070ecc1dc85391806139c81fc68902062eaa601c3b30772300a80cc55f1cdd3fbe1db83b3228e11e43158bd9815e2f6263cc3b318f215d47374937808a24da7f6c61d0c4209b2325c5910b36192a747c3170c1530f625e8c3d21e1301602f8c049c9321c4046818c9c7b1afc83b4e2586c218cc39f4e0f8e2617243a08f5a9be7012c72f4dbd89ce440c2744db18e0e2ce2400c7071001368e1058ddc9b13157c25a4d498bea21ca2c0c0570b02455a5d0c85b1ca11fc61b187f112ed0186100806120dd2d0e27a82d716852e4e02990869717100c04c4b8997122e4c5c583051741347e84c84ab213d33ae03a907c99b7173c8bb4ba3894e18c41434b9d8c6a18cc5594b4f8e2a3d6a58fc3610c660a1a401c5551fdd1f8e2aa82868fbb205441b856c8e9b0c24664470586da39945e9865e838b071470e45a186920d1417945058a0a439a18bc403005e40620f0cd151c3a1034714417f82fe38720e2cd150812382a0bfce0b080a38a2077c44108f9010e0188704805f02440bf802f0e323872017c6ff0e3217a438a871d0b8e17140e280911c1600bc3ee80ef0fc6200c7218deb1b520a840218801062e0b4413e8c070b42374a017c7190e2a1c742e385c10b8a0714705802f1b46378c71e804320f500be6d4823b005d02462e287191c161c6468a87190e3a18240488deb038a171c38a803708121bfc6d48e4310020b4466d417f8c1240fa048c17f0b82171c30487150e32078458f8ba3168e44640f78d6b1f461d346d28aed17162e745ba8b99021a070405b86351a92024468f4b1f83c217043048719050a2d547d18da5163e2d3c31a8e3e83c3182438c87150e3a171c2e0817f03c233ac67cc285145933ae3738b4717162e4c1818dea83c333ac71f863303c22dd2675c283050a078458f4cdb9c3a3fb474a8c8f9b020b4c6e94c038a7213925b2c1f919c92d8e25a8e2896bb040c2754b578a62149c2724b358aba43c2590c52b0afd21fe43f8cdb19f207e4675487f90fe08441028d8890ff364c0fd8dbc900f1504272458389522a821e2c07503e105fe0bf81c58e32171c38e8deb041636a20bfc7190e2a1c742e385c10b8a05fc2c185af0dfe11247058e43078a382c34c8deb1b520e6c021904d03890f166d48e431bd6010c83d8e8f0789160e2c1863107361bfc7248df31b62383c1508043209a41ea2c1ce3f1b52390c6f5863305422c840f08b3482ff1c542e087190b8a171c304871d02fe06ac8bc8b5716aa1bfc25684a51b3e38847128dfb1bb618d415083bd005e21fc2c1417f8c121c542e0871922f22d542e281ab16ca12a44038b610a8213ac27281030a6212f423f8b63015e15440c28ae9227e05fa403d179100e15245748b6516aa12a45ae84b50aa611ec7128dfb0ad602bc2698c0310b5201e8bc8b5516ca12a45ae84b50aa6323c23b8e25192637ec2b5843b099a201a8bcc36b0e9945de29c8e5ca2eb15a4748900e9feb453c7fa86469f33309c7cc8192a2e717fc1858710a0ef0a3418d90769cd31db46b582590c7239a28b8c28313ed3dee3bd8f7aa2df0e5c3b2516d850627ba8b5c28513d945a62f583f8a0eb18e483a51678c7e1aec3a9516586a23a128b1c35b03010bd618e82f4a25f1514897428f86aa0a3a7d1c3751f452f2608b8bc88f4708bc3d14ecb852e3b2a637c34b000218ac19f824e83c731bc0f14b9586ae2e5236cc06f0db13bfe1e78eff00591f1e1aa87c6981f170c607516199fe1044686515f86c239da88fc35f03053f5e0a88fd6851f0d7c1474db3839242223e3c7c703051efe08a87be99e3171488f4c29985236cc1008cf09853085c61446379d0618da729c4710b620d1c729488b8702222a3e8c7d10add457627484e70d8201441ef487188ea21c2885c21503f6371a118c2310c51419e83383dca1d3441467f910b1a19080e8748d0d0406339a8acc5310a4e) (ReplayFast.packedGroup 6 0x4202487c90f199a262a2c1c4a70b05261e2078cfc92ff1db40c448c5864223122b5c56b12a320d442f49479e020e7249fd09b10b5249624d856e923f05d461d490d921a016c4f44905920a016c4e9490b873244c2484c20f1b45241e2a98555123d15260b985491cdd240619283a691ff1a5473648f7999a43e426c445b893a116a477c11f12d12396730895691bf0ddc0c648d5863240ea2b4c3650ad1233e1b882c8918b0a341c98c4891470a2c18286d305bd20366c5820119b91f7627a8d7c8f5b150c273473382e6152c7374569851a0c6416442f387120bca1f6c9dd00b6241a17ac2f5119a016c0d388a6876f22ac46d8f0511790bd617a835700660edc1d983ed1312016c24488ff130e15442b6885b1cb61cfc3158ba30c6625fc4a88549018e11fa1f6c56906ae016c1f688f9061a33244ab8901057623da2b4c35705ea0fb42b4848907660ee48978285128a250c36cc5510f2244522b4c0331312251c1868cc912ae265c15d892487db0bd401983b30772204472d83ed0ad22624897911513b115a61f68815106e204472d82f509120ee45fa86891ece15b42a889d7222a261a1f6c815106e122402d8033121624242a883ed0add0bd6244805b006615a448589090aa21f742b4805b11f20d5c17a8307199115a60cf88ab091215a4472838120f204e417ac327118a016c453828d0b3e165c011801b02e60dbc08e82c520920e4c17a4569806623a2266c6b90e65062e01989af031626d42a3899d094e152c4818543134e148c1da83b90f5a26cc4d1843d0db2154c4d585690a16216442d885d0f061e4c37c898f114613348b9893e899b05bc266884d065e32ec40687471955228e0c589b50f5a00cc4d78547133a129c29189a30aa615a41dc83b50db226ac285885b106610f42cf85970766115c70587551c0e19843068e028db3062c4da8547133a00cc4d784a7134610f42a5890302de150c4d383b30aa212ec36c85690e8e1d0c42c885b0f0621341978cab196631ac406c45509a605f23d6c18b136a12244d5876d0db300cc4d7818b136a151c4ce84a70aa215a442c8543134e12ec2a5890302de32ec426843d1345062e36c87ad006626bc39b87310b4a165c1d9899d0c8e18c47028ca71c7e1dfc24489ab0aa215a442c885b1cb61ce44bb89030a8a269c25d84d3109a3564225818b1a511eb601989af094e267436cc54900b6240a019c31700661b6440687ad006700cc29fc53d0abe1dbc2bf40338a7e0c5c47a8033114d14fe0b9853f20312036011801b1e8e001a3e8c05b11e91c7e18b88ce8db312ac46746d58aba143230cc38b1e4916ee38980d289a307fc6e243178036008c5c58316895b37ec2038e1e891719ac11f43178806167c2cb83b507660c5c307910487d3158429b43a98d620fa218bc4030b3e0ed41d98317221e20346864317876a341418b83a907ce12b424589c8895b100c36c84d109590fa61d983b91f150ea61d983b5038a344438f84d319a2100c2cb859f07660ed48878d0d0c160c5c38c8d13076a341427a815f19a50c5e38f84d107660ed4201859f0b2e443c6828d111a1a16ec30587d111aa27844eb84cd139a154c1f484d113c2228c37f86d909320ecc1da910f1a1a2ef45e083a9038a0c5c2b487750eda344c42c885b1356279c33b86d5109a396c1ab86190e7d23561da83b911aa158428548d587660ed48878d0d0806165c2cf8e8e8fa3165c2cf840307660ed48878d0d0c1616941dc848b09ca148c2a186471a1e1f4418b850a901b420c0e247d1938618c44f344898ac21222268c4d10db21eb61db83b90f591b661da83b30db233fc68284051a0d1b661da83b30db20ed41d98dfb08123842268c3b507662ee2226c555070a1f421f6c4a31209016e1f684d1076a0ecc406844d00b520361da83b707660ee48ab817f0f5b15e42ba85368a33105461144d187da100c011801b013213441f685191a0e0ed438f84051a091c7e1d98cfe8a3313441f683b5076623a428c885b0ae21b66209840d1bf114661d987831cb6454c1d990870a3237ea350d06f184d18de31b85b28bc30c6c87645739cb638922a7c1b3036a1e2a268ce5707d911ae406897687db11ac4748033a28e00cc2bc857b1c5100ce00d817b0052233c7f780cb228e13441f6803311a911362be8cb8806711340b7873108aa112c4bb8893113a1e5c61384cf109a153c45880331cdd134626888de87db0edc1dc83ed1a4e15cc69544d1980611ac4744489876a0ee438f446ba28e1224268846b089a0ecc42d87831cb6413461385b1201e25dc08180af0d1218ac64b88de89a31134268885b0a331e0c72d85b108aa25da268d147091315bc2a785550aa2154c1da83b911dd11ae8a38571089a0ecc42d904d139d1136235914718ce0ecc22684890f5a216c2f088e889131464244844d08d6451c63388cf07721344807889d0f2e20dc613810318ea27642f0c9c50add1346244868911be122e2a086a089131134235914718ce05bc39888e9138a15bc42c885b0f06396c613900f09a2041c42686ff0766382c46d83b5076637e42d2859f005212242458e071a6e197c7e0875504ca35bc7048dc10bc21b6228cc44d228e319c0bd8737076615346348e6e889b451c0b78731076e0ecc291854f1bfe15bc42c885b0f06396c61385b1201e))) (q (q (ReplayFast.packedGroup 6 0x14d40b08511032d223e1c5875511ea17dc5bb419787160d941138249039239941598e6718b206ac73f8bad122a03541448891111e277451b8acd15162b1c185819693bb279c52e89dd216204e45144a5d951a2aec09c89e9894606424eec5ff13b9279e2aa8ab7151239441c28fe093bb42c470b8de109ea07fc71b8c711b99223e5038a1f141e17fc809453587160d9473f8227049207245d68e670566316448a90570b9a22440268535120a23442fb83b717d114d61b282270492415c2e6826111e90ace1c58365044e22440c2805b009a01c20c2cf5100f623d2026c22706ca0e2c026888f18de0d32026c38b175a089c1b283a7009a078c4ee87cd223a072c1598079069a019c6198529030a225438c815f0a6614bc2858bbf18b631fc6108cb5042e2d0a0c2c38b044e27743e6836505660d34033852918660e9c0c2857d165a3e7a294c07d0106099a0c2c22713ba1f341b2838b05660d340338529030a14d423b8c330396013421b812507c106161c5822713ba1f341b282b3069a05e40c290e093bb18ac0008e670716061411389dd0b22190c7bc8267019607ca4f0c9e113ce086410b8cd893cf27846c8821b19a927861058ca893bb0e2c3158001044e01345d689d984c2078a4ebc13d00ba179c21740cb803a004c065497192e2064a4e9c28d06360b224e7c22f20e9044e2a58113031927362e18e98939316b43b34153898a054c28749c58dea1bbc09e47a18c8a1e8202dc22704ce39f402d82489387157c3bb838d0ecd26fe3c18e5b1ac925462b7895108ad1d8e2b0876293771e0c72d8c271cd639da4dcc76f06e21d3a47bc55f0a7a1d9c2d68768848b043447b4243848609141a649b5812e025401646e18e9e148c29487671cfe03c2023c0470e3a223218ec59b063a0a342ce85910dc126ce16584fb192d26be1ba8f651f461d4431d813c8b5b17bc3a8861d0b5926ae373846e811301f41fd405d8c3a17c409e403180ba00c4044448788f6121c6cf49a78dce3b9212dcc2704b616c24d1c55d2015267633d87130df9265e3928612931f014443883e30b9e1d4a00dc01b1cd1262600d8efe90f3006c43c497b803633da4b9c01b17b525b600d8f9a9297006c4b9494580363eba4a1c01b1e5524d600d8bd0923f006c6ce47f380361fca352c01b0d49245600d89b884c3006c1304911803625b2487c01b1229243600d8a5c8fc3006c3f049078036252a0f1c01b03c503c600d80f080cf006c03349058036312a370c01b0dc10efe00d83be82af006c0ab48e980363aba46dc01b2289233600d90fc917b006c5a045138036144a45cc01b1e8122ae00d8f0290ab006c42a45ad80363bd209ec01b0b5900b600d802c80bf3af42cd8446806b017c079813d0069229e2b086e50ec521be03b90068e8f0134845471f80960f7201ac0351f6d176e40b859f8602332222ac5db1ed9114e2f68c0680c300c4030445196622ccc1848b3880f3006c1c78227051a399c5d6817918de1a7c01680791a590ede1c68c6c85eb0d1c19e82c48123184c2f480910c1d016e00d85cd189500ce00d8067000d00ae01580331a4e113c691403388a611546fd402b9c4234a42288e048037016c01988e900361c7c01583810aaa0bd42b888591caa065406a886f1172444c1db45978636416a02dc71f00360a14488402386aa1d3200dc1a511d2067c00d802b0046034c3bf891f0a8e41f43a3859f0b2e016c306802b047d1c7e01188cc87db157c3b1402987261da2011c02b004600a40d0871e8053159446a4023914e06ac474802b004600a445582f511b603a47a888bd07da0e1c40148b1871222c2481c3191dad24061c6890091eb0e2c30a48d58ee23be2458c31920e108565fc81fb042a3752453c8b910df0a0445847d19d72082c3afc20f03ee36ea399cea30e791c7e3e888a68b4b0e343b2454988123852269cd0b03f6372a1f6c8bd01be22aa1dcd14d1b3d0ed610681f7041e33a21d9cd830402335218bc36511a908ee11d8d2083171dc40c440379c1a3402015c037005600cc0c5891f0359062e2698499006623a40158317006e006c3bf890d031624142a9856f10b6396c3c185230b4a167c32f83970ece0ed41dc81ad096641ec2a08fbd07da05240eb890f01c20c6c1328c1e862f00dc01584d30066016e0d684b30a8e247a01bc02b114e016c47a803311d200dc26984990ca20dac2a3838d0ee2247c77b862b120e15bc42f88770cea17ec1d384b502d230e201bc0330966134a015c1a7006600ac474801b0eb61ccc3bf402b8066134c1da83b3096a12cc2a485610aca1d7c70e8e0b1c8a00dc71c8c3902d205840b28deb1b02357c015886e806f134c24c803311d215c442c8e55076a38741d98e0b085a345401b803311d20c5c45588cd180a3932269c03311d2006c269871e92030dac61748f98ee238a233cc6350cf1134e2cf8597076a0ecc306842e89130d5c39a43a986ca240217ac4a311b5006e849801b06520e3417a836b074d00ae2cf802b00460b440f9815d191d006e17a83a90036250c4d3401b8912006c4d582851289006e17a83a921262624015801b09a6240c0c58789025e25ec0868d5e89a715444c482f521260ecc2b68e0b10b61e0c14288f9199a393c49a84d30d66390a4c5c4b31c510bd617a88f492870a144a14989834e) (ReplayFast.packedGroup 6 0xcd481c48f78a8623da046c3770a96263c0138055011a0f8c2e588ba9a1f10ac70b4d01809621122b5c0af0ad6116267ec3b1075a13dc749842699ef17f420c4ceda042309a674c62b015e3a3211dce5b0f06309c11d900e99c715747bf4ce191d200b41ea84e68fb715643ed4cdf8ef2062266ec3df1661335e2fa82ce99ab26143c489e299a30d1419f81bc999f0e5c0de4ccb82b21be474042458d2a09125ecc28d0636189217dc3c705f61a244b58b570c562f647844cc186123fe265ec68f1e4132d61bb81bc995316cc4ae469f8a761a7a653c6f90a21327664e8285115d32760d588ca991f18c44bb446b8c6211aa633c55f0ee615fa425c3b1075a1f6e09c84f910961f6c3cf43158da60e1409c831498cb0e4c0de4c4b8ac643c2437c5f510dd3126344915e988f24540ce412b903204ac1b78c6504820b12609cab309362af24b2cc990d7e25925d5cdf11a2e08146ea48cf851a233a17dc5411756403c081889d18260bea60fc63902790b1e1638c1e9877119c84848df871a0dac2a388de9873330c35c9098986f30dc67a81fb1b1d30de0fc820519ad30be3b983ec97df17a438c860a803300645f748df8032237a47bc01911ed23ee00c88fa92230064488492f803224ba123c019048d26d600c89b480bb006402e49c5803227124ebc01913ad16b600c85ac935f00644d741bd803206f218ec019063901e600c8078984700646a4401b8032006a4c4c019131125ee00c897a92db00644b6486d803221b24a2c0191289250e00c8942926b006449a491f8032247a3f9c0190fe51a9600c86a4922b006448a47e180321f82078c01901e1055e00c815691d3006447448db8032236a466c0191199144e00c851290e7006443948ab803222aa42ac01910a904f600c813c805b00640164c0f80d63e5215ecfad0e9d06ee02b82bc8033006414081ba8b7b00fc2de493b8aa6127c399492b8dca207200cc0191276303c141892a80330064607c235037530161b886c8806f340401b8e2d082a342a601c1f91ba907f66f88dbf03fa36525fccdd31b5207ec68a4215842a2fe46c682091b5d2ffe7519114915b0e5c45641db83b634ca029c4fb00a613aa5f7c77b06d6247a5f4c5470ea52f6e03a80490ba241223c0c0f300ca1e0243ac065013a21d25e8c74100c52f0614991249727174c5c945bd81e616f25dec02f199d2ee60b98561097a11cc30d48bb86ee22ea15ec2bd20b92d6e2a9855116b52e76338873e917b050c45e49099212367a5c5c5610dca1db41cb876696ef0c3c1d94b418ac22d025a7c7d31caa396c42c8f770ce215ba139c38504e523fe08688fe968705d45ff4519882214625a0c1511dd508f629c823c892b150c24a41538ac6054a599c3671979240e1c48902966314e486f4b2d86e238f252ec54722cd279e2e18b4e921b0d0c48649ab8ee626aa3efc63d0fbd2776211900093b3061c23680ce83bb06c40ee4943928606224e4c35b19bd259e1b78c9c92c74244833495f869243124acc34116ed254e2e0905e929f1704607494786ea2fba497c5611dda273c4e249118ac227143b348fb8ac223de1b5838d11bd239614a868691bf1dc44e488d491931db401e48bf871a1dd489843b3928e15b20dec76f11ed06ee1d988bf06ce44743158001037606f41c6834c917f22fc464827d050a24ba464c8bf12ce09ec49d48bf9222232445f83b291870e5c1a643b38032254c142892a83ef0ecc0fb820d19c122fe1c589e6916b059c27348ad8abe1da226fc32109bd08ee344823a911f057c288487f8ee644c2406c4bb04891ec618085a786ae1ec473b459990221d321d0c357061e239439e43699d22109a152cc47073909ce09c8c36847b15742bf423b820645da0dccd451afa0a946b341b78ede123a013c54b11bd006600c838b04e622b2010c3610c6612a41434019837606f400c836b0b31006601381bb004206f41d08018804f169c013896306d223ec1b2894f036e0e8c4ec895f111e216c7288958804f009c2d34019869a05cc00c8006804f0e8c1b481b9003206dc11e823a8033006401380c88b4f06ec0de859994ba0d320dcc001037239fa179c9dd101906e61b288ad07420e8c45f81b9036e22d40b081c105e6230c1818d94837322b41d081b70372169c2cc864910fd297600c8021004e05cc064800693cf06ec0de8367223a414c1a649dd841a07dc67647178aba14e425e8e5d0e2e143a4ecc1ab1192244614288ac911f396c3c1835d197e338a179c1b9037a0bca40fc28b19951f3629c857e8d3f12ac2bf45299ac2366226fc1511dc112563588e5c8567158478b42478fc2137a0f1c3011f01065e24e8494830b1afc82a416d8952128c5514067973a291c3188a52809b05b4637838b175a089c1b283490d3e078c1d3804d05920b1485f8067186614a40db80790eaa061440f81970eea28d451486d31471065e29785330a150616000866f198105b61c58bad044e065c159838b06ca0e9c0268197048e0b2c11388910b9214d40b6818503463d0a0b6c0a3048e0b2c2e48741044e18740b68071129514d6136890504cd0ace3e681cb009e27620cbc38b06ca089c12482b31cce39fc44890570b9a14d40cb81c90b9a0e2c82588f50c3a179c488453580ba3a5447a4197871639941b2822704920ad41d3888f0e56)) (q (ReplayFast.packedGroup 6 0x203c26b803d116e05bc1d883af0ad61a6c4798731109a13de2a8895c89af00f42c288b702de0ec41d784f71246135c4948731114a40e227bc03d0b0a1a7448d8355116e05bc2c68009076216241d683af0aa2109c81c832d10b2216c432833505fe211c3c1881709f213dc72781310d9e0b5c48c8d2f072641c43e08917110e3a1436b44d78b0a22dc26b884b007a161434e891b10b621943c188171c9e040c24a892700462d0448c44d78b0a1a7448d803d116e0eac1d8892109ae245c1b8882f0eda249c43e857110b621943c18841102e393c26a802302061a244e9891890fb161445b84a3123920be2c2892109ae245c1b888b7105e212e452856c905f161434e891b1e0e24641be84d7122e00f41aa83ab0762216c43287831082205c72784d5073a008c081868905fe249c164834122611a762c288a88cc322dc1d583ad0bfa12a441784188b0b22dc447873111e61a742c2803d116e223c19785550ada216c3c181810206125419a9079026212f42a183ab075a158465d8c8118d613a47bf8f630e821d546528cab0cc232ba381c5610e05210e2b084bd0a861d2c3a886bb0e070ce419f891122961da234ec8b70e061a74197888e8e0722dc19a888e8d3b22dc2aa856d10ca205c83c81310e0616143b8876d10761a744d2832d0e9a3a1417f899313060e4c621469d8e0622dc2aa876d111e0eac1d6869d065a3204635893d1ec617fc652469d916e155401e856d10b621041d883ab09aa1a2426b87830302040c17f869d06260c2c4bc88cf13191a7634e893c907726c414289488e0722dc65d888e8d3b063c01e817b193a0e6c0d6469b8d62150c01e876d119235ac19c834f0302040c27584e90b9614ac3b387690c3a03c22c2c703116e223c421869d099600f445b888f065e15542b6885b0f06060442c88470e061cdc2c6800f000a0ec42c48585075a212c27b86d711061ed443e81110d3620ec69989b1065a0c344a4483b8d6232ca34ec03d116e223c19785550ada216c3c181811082216442387030e6e16341d88589075a210c42584f70dae220c3da887d0d3a333441d89da8d3b16341d5800f000a0ec42c281110d3a1352421c83b13c51c0e45b8555007a0eac1d88933111e15b4197885b10ca1e0c42088170302040c69b8703108626a44ea832d0e9a135417f89950d12233a381c03d116e223c19785550ada216c3c1818102060cd483c813110ca205c4208859108e0ec41d6884b09ee1b3c38189a513260cb4742839305fe41c44c14703916e0eac1d8870318f613544c689790d120dc44e94933916e155469b8933135226f419649339a6e22dc2aa884b084e223c4328335065e205c499898d073a0c4c49c49339a6e22dc4478335065e109c4328817165a24cc74288ca92670cbc19a8979073a0c4c4994d37916e223c699c771197522a60d188a89a5b1a2483b4d298a8622ac3a54ca9807a32a44e04d239d4a1004690c07d01c1210e4ea898509af00f4666810d0f92210c26b4d118dd21b7c09e4ced807a05bc1d883af19d931ee01e83b1048930fe2a1874f0e960cec31f86390fc2091c7a287f298230d5409c855912e12d5e1c986f10ed526de26189b693bf0a2c1828f3290f70dd437a89c511b619040e5887a8ad7052c159419d814a00b20abc56302ae0672071c9c512221d8c1cb80e282270ddc0138113023600b2087c3770ad610cc08780269397057c01345ad8eaa16b24d6c5c30b8222ea4a8c3ab075e129c4a848ed96ae11e2452c5531239135e1d583b109ad15ae02a901d108a22ea087c871117500f645b803d11da22944d688f3139622942a588fb1196272c4ef8c7b05fe0c2414d88a5033e04740878c3f1231043e2b5800f001200141d883af02e215541c09079207204fc3de87b5021e30424efc9df18f70cb446cc55311b1277e189830f1265272e2b588e2937b0c241878995165a26124d6c8b718f634424d0c5531341239e3bf8258807b22942b5803d11cd263e19989a091cf23cc64e88e718f6238c45486e5103a194446c83338aa6128c199495d8aa6272a447c3b1075e05c42aa9038807b1db44c789ad007a27040c4828312b900f624786a3223217241bb803d1a461b94453887100ba223c01349ad931e0ddc01e89bd091e1a2464e83ab0762135441f8e9b13be229c45f8d2d0ca226b42a98d2093bf123c34483b107560ddc01e89bd09aa210442d82ed193a277c6998d28937b26f44ea89a50ac2237a699c4a311c634b645f89a09a5340a4491498f8eda11241bb854b193a4464247803d1c920bb4691892313be15544c74d238d4617241d583ad114e01746fc482f8ae220bc42e4d21875a0ebc251849098f7155463d4d1786ae1d3263bc3991e1523762a9849290771db465d456b914a3274473883b0aa231dc1d583af11a6345c46e856b004d23761d583b10206047c7c788dc9a2f126c46c483b907631de63b8d11833e22a263bc8b711e605c42a88c7698f705c463bc3af07621cc481c483b834e20ec45bcc9d11cd20ee465883b11de0a0c45b483b90762374381c55107560ec42b68cfd065a216c38190a4907715441d583b111da23743b6856d091e216c34490a486670eb41d7883b09210cb61d883af0ada0ccc42c832f065a21321b4c3690e79263e1d583b1075e31ec63b903886670ec41d783b30666) (q (ReplayFast.packedGroup 6 0x22a477e48b787a6201a457c8b9202922a6320863b1a21185675890950c29223e2b180e5111e2452343c4c30d0d2296012888f898a43422cfc3510b3d21a60a78868910f057c441c18d091f02ec2474881815a044a43ec3010d32169a43ad101224e0eda434c1450059215624c8583136a0fcc218484b860228a2423c3891f2d117e22f84b2811f152c047484189560f1c218483b86623cca41bc1eb121d20567d180f08c9703c48b7448f818200b2066c0f30f6d023e417839706ee05cc62a876d102a123c88c86a30d5e192c3f9890f0d8e023c14c80cd004d20561bb876d091e369448f86a3102920be3b68fa3135e3d9440ac7f30dc645ba3e2c76d135d1ede09f87b39ed600423d5c6dd0fe51966320863b0279065e32c81968bb721941a885da8f1f2ef4078478586ae32fc4ab46839f561a0c638478186b6060a39ac7751da11b862e791368db7032c7a146d78c562f7a34ec3d509d51a6e49b8f488ccf0db44e94661815e040c79f42dd83ba0b722c7c7831ca516362ff83110e21087610e8c8a8b1312ac4b5458786da093a156c2ad07c1001600287808b0b001443a425b800a096a28ec0050b1d146e002878e83bb00140ee4011800a004227cc00510d113de002878489af0904166441b8d323dc21d8c53b0956319a1d7c42f0bea219a1d6c57d1c150cce0578f12865f2f4c62b8f1b05310af61ae8ba28277156c32c80df1e0a3aec0cb403d807a286c0d2813a843f147428d8805043e0aa2156c017099109e61938bcc827704ec5638553156d04ee1d6803d1436067c09d418b8f22437209dc18b027627fc5658279149a2adc72884a310b640c43c1862b0b6202bc51a82ad050a2a62156ce8d176d09e61998aca831727fc01e8a1b02ea0cbc0c58acb03122ab41cc80d3128e09642a18abf0906216c3c18ccd14ee30b413085ef1f422dec38281ef051a320a0c5c32f13fe00f450d817501a6062c5318227156e3944251885b20621e0c31585b1015e09e453b836d171e098213cc9ff156e394442d8e5b201e1a243c185b1015e309c08184a3206218ac1b18ba3155a159c7508f3f157d062e0c5827883b7128c58f418b807a068c50d403d83162b1c2aa818b158e00f40ed813b8ee204ea0c5c1a90315076e01e832f0316446431d86410c560624556848f0a9605cc1ba848310b620cc1568a63072e089c7af82bd156e1fcc3028247015e023c013418b83162a64197803d06ea076c667827d14c5076e270818b865e00f41ba838d031621543b88ac7146a076c5318b331da22adc2598ac90646128c2ff8e2d183617042c341db865e00f43b881da855b0ebc42c403d807a0ab41d6cac7035604ea156cacb065e0eb45318397044e0ec44ff817306e60d3414481a715320d5c5d18aad018e25a45e18103023e29dc55f91150d3222643fb90e505590ec61978acb046a23841d88a9907022d3c7268195156e019472880d9039e216a1d8c3ad14c60cbc1b38cc71e390ebe72a8f05156d073e3c18e5b039d09e654c827914690eb655b83ab870e128c1a7c0df1005076e12a818f06ce0e341d38a35156e03b418f80df151230340ed43359d222492199c63306c20a1c2518ab6839f00141b18c2703061cd4079803920c9014e0e790d300a504ee09d8a98865f29341408a34865b24fc24141538646013209dc285146900f62ad8ab6801f0f5464b400b8796450a004c5f51a4500160a9869d107622dc46c8005116e0cb418988ae800b1a7445b89a1007a22dc0b783b1075e40e4002803d116e0ec41d7816f207232ec1d68c810d3a19844cc8153075631ac20d8f63192632943338701195e1d5465b400599661a744658689007a22dc1d883ab066615b442d884109aa0ebc0b79039065e1e0c0c0818310ca205c42e87931066216442383350b0a16340078009000a16241d680231d0a04443d987b70f7622043d5813b09f21b6c38483ab001600141d782830ce619bc22b80b88667236445b415389ae22dc1a784f70dca207432881530666271a0a9c4d7073213dc78586e5103a3da426181530dae00f4485876d0d363a8432888b704fa0ccc4ba8981122a1fcc1938121039a2f2a36bc4d709ee1b9440e86510d3a263c45b44f78d3a22dc40a882f0d9e1b5c27b8cfd13511b5e45b8cfd132913de01e83550dae332418088b7105e1b3c67e86e109ee1bfc45b89e5130a1db466a81ef0a8e18ac4a889c089ef22dc27b87c5007920be26b803d116e05bc1d883af04b220743b6869b0e620d8c370884d10b2224c5ce856e902b1b8401e84d718021b9c40e869b0f8b1cc445b816f07620ebc81c46e189ee22da34dc651116e0ccc4e8434f89ae15ac370869b11e61b5c26b869d0eda2324600801b1e1a0d3c4c8899b0b3e25f234dc8b709ee1f1442d87830d3623ca3e2c483116d1b8601e88b702de0ec41d7873106c61b8440a88d311c6154442687c510b2224c2d88bfb0add205645b84f7007a0d8c39888b702de0ec41d7884d19da1f1442c8893020616c42b7900f0e7e02bc24c86890c562fda370c56b09ad1b5e40a883710221e0c45b86d7105e212c21384d70eda242c06983990dfe1a7401e89d513523334727898519aa040c19386b303de0dc42a382cb0c3a1b840e58ca8909722dc72889d0905f203c01e88b702de0ec41d7873111b2213236bc8110f06) (ReplayFast.packedGroup 6 0x28622d4c5a91569246e45285671232154c2b7885b10ca205c0d6859f0f0633342b586ed8dda2a1a48cca17157a3a842b58ab4922f28340a58128914b27cc4f589fb0aa615bc43288170b3e27d4376c6ed072224cc452490b897a150c1ba86b1092a3bf473c90cc9197031405d48c38a1e142c0a78fc4917714c486444ad8df225aa0c6c4b5029605d4714877f073231dc4b58375115e1bbc37a86f909fe149432c8ed31c221d4c5e9908310e612b40c648af8296158c7b48cd70a1907863b6890a82ff0784025817e914b06642884883a2ca008c4f945a98b52333242acf2d10a91e1642d8865102e1e12440ca6d152e27dc7508a9e90fb0f3c21a485592322b0a425cea115a11d8e4f986951405186e54b85a794ea2b0c3668a18891f05140a7886911723cc222cc9f7199a29b2219ca9713fa2b0c0118a86877b159c04681ac86e70d5c1aa8a0484f305dc628418d97120cac6ed41298dca25aa08fc9eb141a28647508a20817722bc05f802c811b05cc1b98561033e023425e8545025223bc30d811f0a6e245c1dd818d087602bc05d88691efe143443783f31f2605ac44184331e860bfc89283411d560dec0e58ffb0ade09e442c8e5502250dee25184a7155109e62b7885b10ca20cc40b845912ae0d4453840c184fa282a046c08d17b20e4c78386f90ac22fcc060837302e6159c3bf894904f2197c1138edb0cb232b445d427982a217c428841cb8aaa154c50b411394b23c1454a410f9b8a0b4c6ed408d821e044c04689510b4d02362b3810f17861efc089854b1106047401380bb011a2154259808d12ba25446fd884b0779044e2b3810f178612cc060877f022609e40e5888300260fcc04a8437086217141f141cb86f61bd43df819f0ac20dcc0b985250a4e14341f9848f0ec6089c89582610396094403185cb0b8244d40b484388ec7123c1b980ed0ec21da41a180ad17fa00b23b0cb7b1f4225d21bdcbe3123a220a13cc7bf023a067c1b9814f1106123c293816302c21d8c13c85090ec2321c21b42798ac21d9c1a1839706f5044e13c810f818215842b3810f022625242d386ef0dea271432c89ad117621cc2e8887d0966031c126487d8a9605cc43e8439114a0254247824c8b4f25742a5819f0ac20dcc5f1850f0a5a130c262848f0b4e258c44041138182067c089410f8182067c2b0837302e6159c0b684b5022615c42a5810f129221743c9887d114a230c36786ef0dea3e4432c88871176261c34487090e1a17f45c448c38182067c0898567096a05b42b88865102e1ffc4ae884a910f089c461487d818e191423d484b9ae6144471382d91d6237123ffca7f14d6283c54686cd87024592089c1130aaa15b442d88651cb6205c49083810d9a2b448b28a7c8d9b246c7968bf488670dcc016848f0865169e1b9848f117210ce08d818c84f32f0c06084b6830f0c242d34113942221f451040c181823f5c0a884df12f207a44b740c18dca159c08980c1096a12cc5f1896902be25e2089c6e5033e15841b9817317aa04743df8bc304f2061c0a781611106123c29285270a16044c1f8813d04560dec1308eec86f703b43ff80ad227a21a2089c1870866044a0c3c327023a1b942888ba912f1044e3df814f02c2220c2478db30225030637280c117c625e40a2848f12ba04c40cf856106e605cc0af816102c625a40c689230a4a142c1f88187044e0e5c776865b12fa191c12881d5044e00540748c58860f0c1c4258a26830f3a7c0c3876b06860dec4c1824f0c560c1c3668c13110d0c1e186830714d5221e67982011b6d1ffe84f8248830f232c7d0904481830dcc0608113030e053c0a28886830f05b4372819f0ac20dcc0b985110a1e25e475883f70986131414c8e271c5235cc6e287ff05b21f9c4c241138dca067c2b085250a4e061c48e850b029e05144348fc511721f9c07680ac81831b942b08373002a004c08d80c1022625e40c681630a4a142c75e8ec10b3a1644365872a877b2a0c54383bd150126165428a7f14ae26145074987953a2aec50f8a67130b037c7ea4983940e28c4512813b145d26062538a928fff1d745e987fe92fb16442ca859305321ffa25bc5670efe12dc2c18e2892f3067c372856106e605cc48e850f0a5a220c26184c5091e063408d802d117202b404980ed0ed60d3413284df217125ae4b58510919742ac465865e92eb08ac127496b903a42540704963812603b43b5865d0cb239f24aec14f028a123c4e549518a96220c0a7801d0f7e04742b083730dde1bd42d6865912f6446411587590c5243fc298816b0a1a26d486a49498c76427445d49398c463c9a375c6ef0dea19644bd86eb17a51d8e2b0876312721da249fcb7b0ed124f61e8805892730d047e9415b82b6055401648f39b4e23ca49bcfd712673ac426f433595062a1c5358a85066a445243eca19141e21f450649298b3e2a3a493c9b502d5248e5088a9314fe2a5424d844c92432a5c54f911514d9245e48b861a91070dcc08e87bf110524762929058923729ec88a8ac292332b4434c8a7a922f440c5d846eb868e1baa479c28d05f9238e0a2852c88f312d423c48e18c8618f409e48af915e00b210ec21d1755236634784d888670dcc2198962857f1c9c15f872c8a3337f428c89871bed234e30386090279233e1ca8c4691970a645e948a99d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183a0fec1fd0dd6081c1098d8c843b2eac10e8cfb041236fa375cc031b5d1a6e113836721ea3a322e6c05107a21732337c5912059199629985168c5316542ce860e8c3741cc28845878716089c1b38e8d0b0e3fb4323460b8cca19bc71545cda19e09322d4cc3719cd07fe67381ff19e9161e12785cd0491160e33e8cee8a933b6c47045179da60d32270c9df14d913361ae835b15e1124e09d8a9481ef10f406f80f6806f00dc6858e010c1617ac2a444578ac6052c46743bd81da02ea16bc70905ae1c420c2c54303090b0e292877c856b049463e42b1923a14b4288850f04f20fcc1f880bb11c203141e58bde831b0df41bf8a56825311147da408d811a159c0d682b1031a089c1b6814b0f7e158c46781c91db204a2158c567011a063409481ad05620e6463b814b0f7e256c1b682b50dde1bd447082c3077a124c1158823049e092c05f8c17124d0ef63bf87550fbe0aca161c6ef0dea23842b38c77031a05b425a88af1c5214943bf87550fbe25ea15ac399029625ac12c82c30efd0ac61de81ac8253159c04681ad029606343df8563025212f40928f7f0a1a17d415a8395119e3c2c00a8013059e26d44c4816b09d60ac45a142b5825202342b3818d035a31dc0a585631efe12f428685f508ae0db426684b3188a0ad47a4876101a513361678c76896f17d42f48436825304a42b384b3096e0dec2b3808d035a06345a18e29031a02342b381ad02961efc2b188cf02420e54785836d12b6089c448877f099a025c0b582b109c21d5437a895889c3207448e87f30c824542266c14b115e25ac29285310eaa1bd432c862912f512de094808d0ace063425b82b506f638a215ac1ad02961efc2b1895b06da1dfc1cc8c77099a0b0c37786f50cb231147a484e10e861af43758879056a1c82270cc4522a2149428683f31172161a161c14b06da207448e851117c617c47d0870505864542266c167099a1bbc37a8659174e0d1c115887910f6254c34d44cd82961efc40e851117c617c47d08c4511722e9a25bc1290ace02340d6814b0b0638a425b896b0eaa1bbc37a8e230cb2199471044ad9f8a032c12741298ace02340c6832717aa06b44ad81e10dca31dc2a6881d02521fcc32d888f02422f3210fc755043d125e36088b6892b12f428580811efd124e63b825901a63c6c622896c88af12f409284cd064e052c7b48c4b10de05aa219c5170ad90ef663b8129988a3c6c372881d029604a42888be30be203ac45c8fa10146161a161c2b51e9d0ace2a3897a843f1f7c4e2418d811a063410f8a6d13ee2a541ad82b3152e394442c885b1caa3a6c3c188331cb6458c0c18103015e31f4549843d09360ef454e8e71153e0dd42a182c30776115c31588dd142239f408943bd952a2a4c5368103152e154c1ad849517462a7a159cccd0f062e8210fc08d0ace06b424b84330566087c1de84bd031a12b4728885910b63a6c3c18e4f18ee040c06a8c7d20f60f9424984e11565124e2a9843d0936124a270c6ed15621a443d88ccb150512b62b583bc88670acc10f83bd011a394443288170b3e332c4fa42b3811a159c0d6808d13e6087c1de818d056629ec2198a7d092f0ef425e81750ac6150c29b843b043e31dc06a907b1ed20f944a1837b1d4d10ce2a986ed14e2249443288170046332c53542b3811a27cc1aa821f0aa606341de84e114fa1bb45d18a70843f02342b381ad05662aec0468a73077a12f42198abd043e12f47b48ccb12862a14554837d11063c04241421f811a0ef425e818d14e627ec1598abb16a210cc55e81750ac6150c29b837506a231dc66580a9150a41ec7b4837d11060a2c2fa83f30dde1f1c407881111d2196405787f5043e13a2219c6910f623da437c8a84856729cc1de84330396285c1c0835116820acc5428131060225c2219c08d13f629cc1de818f09c224621dec08d0b52154c1de84ad122e10cc41d885b10ca1e0c40b8ccd0c3510ce04685a90aa60ef425689170ac6052c728885910b6219474d8783102e33342198c7701aa125a48bc351140627f43b1830f0ada0ecc42d885d06621fd43c982a90e22083c4f644ad811a159c25681ac9077023472885a8877b0ef404689f30b52154c2b184ad14f6052c2b6885910ca3a6c40b802314d631dc06a8553092f128c24b44ad811a16a42a98e5110b23a6c25184ac8b5329cc4fd8ab51d42333455e87831022167c54285a914e633343c1881115762d4441d916491bb12f463b80d511ba0f9483d490b8fe624ba24bc6f9092e2fca10fc689043d22a63bf8f06914b31e47ef47ff8df20be2376cc5f207e31f22d4c5610eda1f62270c375029622a2256cc7701aa052c372881d092f144432883e5092d06360468567095a2a4453689f7152a127c2a9856f10b613840c681ac89c31e0c6668a9722c6040c72d835b12162a7c4e48e77137e1a242a084eb095e3b246cf44ad82da02342b384e1011a16a43768355114a12b40e58a1f0ade0c3c42d886507661e0c40b837d199a1ffc5a08a18895b229404685a90dda245c046857110b621943c18817199a12b42194917897a22bc63b48a5811a16a43768a7b141a15c44328817004612b453546ed93e627ac50189fb06a20c3c2a983b306fa27d4256c159095916a604688a5122e246c48585a90aa615bc42d88650f06205c666859f0dda) (ReplayFast.packedGroup 6 0x19563ec86e70d8e0c8429187c50bce1cb2329c4bd10050b6e32b86530a39088e1b18699199a3a0c19b41dd86c61cc414581050d1a0a8c34b878b05b6088c0ee45b5938a26da21fc43f0caa18bc11185b4836b0c2434e411189760912008c011022106ce0d981b51009213e2ab884e924b23fc87c90da91b312ec46c48098976202486e4923839200b2490c5572245246e1b881bc923314e4274491786c626ea34dcf5107fa3e9434d47cb8c6a02dc2d987cb08b523d63f0876a8c830dd432085c30ea5239621c85eb086123762e382cc84b703cc12d48b98d220c3c15248b18ee644ca453c6e5185d223e72d8c48910708b4016487996ea16cc57646b98d721cba43ac5430c561d0488383bb09d9126e1068da8823f126c08f4721845a1c82437c68917e90b261a3833d0591205652185b313ed07ae0f588f49007150c8a7884290030d4c1a88a3e8f73236c166473d8986456a390c38f1e71013618c804c8e1309e4016436186c2062a313c627088d1ba62f98b868db727ec2d98a488c4f189c1a6469d870a3042312c37112c918760208fe285cf0e944f041ed85ce07b2305c6e90c251746338860a85830b0460b45cd8eda20522c7c1230d39161e20f8d0e83b7154c0ed412b868e04aa266c3510999153602d803c8a2f1c544e6431d871e0c72152c3550549145630e89d688db0e044b843bf8426200203cc36d00f10d3e5bc875285630d4c1d9429586ae0eca118c37111b61d3a008c7b9002107c63b688a683ab154c2aa8b0c823f0e1c1a7408d97aa1adc09e4085888a08c202dc08d010a016c0d181531106223a02dc08d010a047c18f815100b607540c8c56117e61be443c405b811a021408f81a7063e054c0d1838b06ce15843b88b4117e618940e5837b052a15bc36d805b10b602bc3c188e50b62245a08fc08d0ee202140d1838b044e06440ea8fa5023e05e42998c6f1d1221a41fe807d0a29047e04681a31dba03540d38561117e02140a9838b044e0d9c28b88871f22143c09890a702be3fac08f89e912350646046808506ce064419a88868323023404281530ee2069c0d181cb117e0dec2b7885b1cb60ac40f88561077e035476e81911f222f121dfc08d010a054c3b881a70ace0e940d181cb117e0dec2b7885b1cb60ac40f884b30ac23d442c387551d5a3dfc85381310e12113476a8a8c83e30dec04680850716089c1b385670a9a07c41c2880301aa3d442c38ef1073e21bc000439f8a2e0fa219ac00110de31ba102ce5b04090ac650f8a0d0e7a2882108c363031507c619a8a8e83d30adc71a41a194ce037c55d410194ce3c1455d4085811a0d9c2b0838d03d2023445f80850ac223dc236838d097a0d9c1d2858f03421f44615804902c2059403981011efe43c404c83bf069a1bbc20f84eb0ba23c52042c085011a0d9c1c6856103d31da43b385ef03d2164c11583a71f420d9c19187211a06092a042c08d03460e7c1d281a706ce22fc2b0877103e221d446e88b1012a058404b8085084a0ffc28688b90c1a14cc4a78210810b02340d3856703460e941cf88bf0ac21dc40f8887511ba22c40b0808506ce1f44158842f0a2217342e9821e856302340d3856703460e9445f81f10ee221d446e839f0ac222c404a87d1077e025c0b0808501da22e448c80bb05621efc68e823f0946246e55d8ab5150a27ec4ef8a72923302340d188bf0ee221d40f887d10ace0dec2a689190eaa3ed411f861f1e75246676a827b14cd23762b3816d096a1342458cc2b07fe18342e381f690eb28e451d8a33140e27b41b1855503150b9e4b78fff05ce144235acd57040e352a2c7c5610c260ffc30685c70d6a17041e685c3049613ac62f82291f6506861b38a25147228c451d8e510756216c5038e5b03421cf44f68a27040b43cc2c741f186ce158443a8bf30df217cc5c381f111ba197c45880130409245e3c08a7c91cb27cc5028bff13f92376137865e9197283466689ea91731be40a882f889033b24240824a916f086c1068dae9107220c03e8fa51e861a6a441cb3302c60d9c42381530716089c2888edd1105223e599838b044e0d9c7a886190be63ba40a9884718b23a54288801f11073e44612834c8db73e9436d81530d351156103845490f71ec4306426f84562c620f4cb7b04dd075630c8f5107160d9c0ea831f03d2189414a82931196016a0eac38b1ea218642f9822703aa23842618c591d2a053c28a41d59ea218640a9838b044e0d9c746824b018a02fc4348c591d2a075400f85150a6625f228ac5610eaa145243cc26505f121be3158b2a85631d5485582b0810b068c07684b3010a108c0b08095012e02ec262c4c5091f15842864085834603b41cf83a506ce0214236c96f03da117e0a88ca6810b15842598c2b08420ffc30686430b8e1ad422f846d018a09e405d848f010920ee7e988b088bf12cc22f846104991eb625e87ac8d6b170435a47b187e217a42884101868e040445c44d189a2376a390cfa10e411df62b08bf28ec310dc21885c51129173684f85cd204a3d2a3a1c6fb05f11c864ba865e80e701cc03b90f08e1312f40af80fb09d63d8c28545a9898616a2375ceb121aa0be20aac155178116a637988e48423131445c8516840b164c0ea41fb9b3e081467981fb1b6d08161088b6483ef07dc2d48211040a3612374c6e9005e)) (q (ReplayFast.packedGroup 6 0x734487449b943603840af81a30936159c47389ff111a0e541788c5d059219ec3f9826a830f2cfc5aa8b53030e2d1a50dc0e501ce1a5c83549ff851a052418d885101c241ac072869684cb05247ac82650efe034a4adcbed0df908e614682388d0b1c344ad8a2a8937052c3428456806b34546c08d5f1b52126c01a49e98c9a159c1bd84b300ce38ba4f2cdeb1b52084c0fc8e3908a6374a22bc7bf08ad278e090816b13b641b416549db812e05aa10dc9db19e6086c6ee4815902a2a4a4edc219042e34224ebcb1d16362b6c0118b2493ab09fc528498b86f6262a4e8c2811455154e2a98b0493970edc48690a91395022e74a808a939b17dc288490d872e1d54377890c876f197437a83b6924f16442c9892693971fcc1db49c7850a0a0452149c18eaa25644ca4991932228824c6c98d15e926fe2fe8a38937b11cc12849bb998a216a389c6b70e2507be3b681ee8e271c4c3f980d2936f103470b49b38d4e243a4d8cd1319a613d468249ad8a4a4422486c90d129926a61ca817501ca039c131894a916f22dc5da496393262d6c14791410305237e46f8b588e271adc353871312c5269662c8883068e327a24dc49b1a29220e4418c588d070e540ba83470d06266a4d0cd7309ea38424cfc567080612a45b1495d9cb61e0c4c1895c93370d1c14887f304d12666857881c932b43ac498499395d22b940ed8ada930716c488f8a5292c71fcc40e48d184ca2b8c46848df96c2076c59144d39aaa35d426980351a151ce6040896c825b12f409646db82724362080c10100790e461968210820304dc0808391023e155436d87388f37112403387831cb625742d9897714a51b6e0d3805b0906216c3c186da872304dc4b2805b04ee2822108ca05072227f2080c211026e04041d58aa882031ce410881a7020204da1c8c9ef06c2280a080c56111be22fc02d8567020212f42a08125056a13a41c88ea902da12d42208c9109b504064b1879b02020eac55a410186c61554709818b02011e6e1c3898317c1127e2aa8f05093e1e6a1c8c4bd0ac2125c4e28391076d084639c813712ca22fc1084991943e282450c81cb06c1084650a856111be069c4c8805b144205b450b85710422216c25e85411cb6245c4b849918ac2237c0d3805b056a288450b82118aa609dc5848ad304222c1a4c7c16d163d26367128afa930f2acc558818b155520f61b1855517c241e42b6883d04b526165218361152d260e06f8abc92fb0e1c2aa8be10ada41e406f885b15de2e944cf8783051e096a4b8cad31c4a2b6231dc893113a39543cb81930c76309a0e7c3870aaa41e45f0856d00ca035c42d8e5b10a6073a39cc73904fa04da39cc739118a04da43cc879173123161d5827b16911ce609b827d12ca04dc13d8af889db09f413b8afe820f128c50b40dd86aa0e042aa856d020e3f541d9907910b6037406c83090f0613b40c14137840a295204ec3850aaa15b483c8be110b604dc3c181cf013a16c2342c12102d5161685d88c4820f0e042aa885910b639543c18e4d032a393c61a810b020e1612102c9710e721a140d3854d084e216c1918365040a27c2342c9710d0a28f22b9c56d0ae6216a4bcc5ff0da60c2c387419d897a2ee40ce915c84b7019412d81808e73259439c89708f2302740e747398ace06b450585550ada216c72d811d06de1cdc4bc831b221a1a245fa87390f2218c45e18b8292f315542b6885b1cb6389442c8e55147a2f0c2a6879f16fa12245c0497192e229a44bac323120106762b084bd056a1efc0b98545103244bc02d8c9b0a6e0f3c0ce401180720042276c181007213b24b8c94f14b11e465c287911c4a2da24b2c96512a2068c52c468583b6297a14cc68505310cbe0ba882704560cba4b6c009204620724b2c1a312a209ec51546d78b6225dc05786d692c709dc4f7410f821e35ca4aeca051c4a27ba479ce5b0f060d8c2d88c270e7e02bc081862b13650e4632f85f10a1505661cc83910efa1be40ac88f2845308a480a495b861228a24a8c27d129f0a14512494984fa29a24a1c4a3157924be1c390f6923f150467042f782860bda485c62b175d240e19d8d6891ff005c009815c916b458468347b780aa0f7a365d0ab15e61b2a3ccc1671de622d2149c293022e43ea18cc319051a43ac3068fb10bd2240a358c6bd22a10b8609c82e10f3d091e3588c3f0c7218fc35487f3048d1d9647288aa8eb723fc3cc88028d631e8c61f8d290d76197412346a3a1562d5a2d6c76d1b4a23243588d6b06760ce4777863901e204f43b285e70e4d0ace15986390c7e242c4e286ab136d0ace2a391510f460acc35e865d125d13b608387b6869329742a3865b0cba16b43f98945115612fc7a2875b17d213b41a480d08c970e5c3b68da50c96247c19d86a30fe6273c09e46a38eda1a8c777464b8b36197432547e18c7218fc3f04933872e1584499876b0cba196c15988db0c7e26dc485493386ee152c37786f50b5a242c4e789278c7e0aca17ecfcb05f921ee21e8920905f21ec30946578eda195a401c35b1b351f661ad8f8d0d2a32c23e2cf8d21f223fa3c5c511123a01743a846e981be065a34ec3931dae41c4374876a8d2f0454090802c8d1b1b1c37383210d4a1ca231dc131182917363b681ef0d660c9c31d85cd0e51195e1cb882f0a4644ac3b3865b0b99) (ReplayFast.packedGroup 6 0x5a442d888f165d02c603f804f006a0a6c08c84cb024a06142aa856d10b61e0c0e5836506463254146811511e2294c5028a8f130645541c280b1016a41e45f08133000a310208ac29b024a0d941918c95051a15542b6885b1cb6132c08a89ef148222cc1c2883c839715542b6885b1cb61e0c265829b13ee2a7c4638815201e20f4344838511e60c6c53f4185944227ac5048a110c6e0c8c50a818510b6072c2b641859cb623cc344812a823301fc027803504360d94191838b043a1554108856d10b621943c1811914a645540818c95068e0a341068a8e823315541088783130602bc72d81710e620d8c2388c2712ee0a2414681030c5604641178391046e261c405847b070a12640c2422f94963f7c528421d806a264210dc1d50091045608a915e841b0e145f080d5181106760618c9482ff2c3c57f8361162504ae807915f15a501fe0bf804f006a016403f881902d2259c095828d0682061e6048c331e8501fe2aa8fcf043601fc51d8a39031628ca0bfc39b006a3b8a08ac689165d01fe18989d480b30e6c0fd40518aa20144856820d0ada216472a902e80a315440bf819c809f00d403f83230636058c0b3856700b206b40c380510f7e009c4998c9b022a3d0c1cb8c59110609ac1a3822f009e19743dc405180fe0c8c2b38035035a061c0b38323004e0c6c01a8051215a00f410e823994fe08c61c29084843b0bfc01e817f041b08341c09084841b09fc520417f82fe2cf45a68273169505fe2a8838120f20ecc09c817e80a30e5c64c86bf0c4a13ac1a3829100a211d42e58f530a69067657c8af515ee0df4158418780fe0c8c2b38035035a059c0c3820d103215140ce420d80fe0c8c17f820d0aaa012410dc55507023f3c1d9420d864607ee01a90ac830f01fc191803506360bfc01e8551215a061c2b641cd827211b20c3c55110b239543cf8a7f07020a54547417f86a62c6a0aece9503e617b421b411989f61b8416541159d2a27340f940c3851a21440ac869680ff00d42b3807f12020e5c0d6811d004e152c4b383470522086a03fc035043a069c03f81250232057c09081150186159c02c8397074e05fc2b083b702ba3a546158613209e2654498842116520fcc4ac89730b8207ec441875501520dec3a3891d08fd057610e80350186069c03f81250242057c1cb856700b20e9c0bf83b70ac204640ae89c10a2105fe08c803d02fe30ac82790bc82ff3a540ae904f1f622234294820d136105760e688fd05cd046651d89931e46237c4528a3880ff05ac10e80c30ace00d402c839702fe061c08c807f076e053c11c81f3190a30aa03fc8ff02ba318c038807f1f95061e061821d02fe159c01a8059072e0e9c0c38c2b05ce073474a88fc82ff069c2b3803500b228ec4c98f231472229446f817f007a12f41188239872e272c1d342318d82321424b84b31ea908760618397006a159c3bf81ad023a05ac643813104620874178807f03e617cc8b742319e4628a422690ac8187159c01a8059051a21440ac869713a61e3462780c30d56009c3f981ad11aa063c29789068187159c01a828d10a201640ac869718c61e3481b89d3018608c435680e90fe60e5c019883704d508c618c8bd9051a21440ac8697206e13ec4e990091d4a10d487481cd1459030e2b3877f035a030c4f4421b87fa197432d87f311b641044bd41cd8ace05b425a821a831f1dc41c585a50ece197432d8523046105fe2a8856d10b2216c72a8e5b02fd061e642860d1f6216744cd8b7e830b2a348ba8a8682ff26343cf8b451636214c56f415982f21c8202cc36f1d99012654e8985153d00d61ca8035064e0aec023804901ca039c34b82cb05920164861872b0e5e1b8c3aa8c0704d1016601a83271436012602382bb064e0e54070814702be0b2462c40478d4e1c4a01ac19f006a21ac0b481a30ace2f7407280470d2e0dc411c837101ca21ac1ca88d1192a25cc4cd80490d7a0b2a023c5670346239c01a886b02d2039434b80470296056422b89db0dea0114025804921aa22bc60389e3187a1a2428b8e990b922f7c25787d10efe05fc0c34047834600d443580e50d2e159c4738169008e223486082cb05ea19ec4ad4047834600d42b38169051a099201ac19f006a0abc44b8035055e0e540ba856701ca039c34b804702960acc22b80cf09660dec02c881d12d63da432e865b04c6130c09e88211279016622b81850566052c07380e50d2e27fc468818f0dde1bd40e680591b3e0ae445783db2122149435842b98dea13c420183d1121a134a023c0e701ca1a5c4ff8035055e23441b8839502ea159c4b68047103a098c4d48821069a266c49380cf09660dec02c87610772171484b8a2c808f068c01a82af01ce25b4072869713fe23441b886cf111a011c3418567057205b425a9097040628b215cc437086a126427d82cd0d1241a42b8885d0f261a1451c42af93fe286c0708141028e03841b88395134a1af435587f3133100d624d889701ce039434b849b0ace068c47389ff072a063c0ba877f0e36098c41082af008e184c278814b080600d2157c49b0346159c38d865b0cba1dfc47389ff072a05d445b82af08ae244415c8ebd096a05fc51642b987a210d421c908909fe12cc23089d907d10abe2b3877f111a3a1c68a899f1c7e258c2dc8da8839b0e540ba82b9055e))) (q (q (ReplayFast.packedGroup 6 0x1147cf418f828e05848a14185831e159c25a8e1107ce06120c7ca9514e6167c5424185952229bc2cf8a80806f00dc5f78518823b06145f2881d01c2045407380e511d204720c3c02313d9061640e811502be04745f2414b8a8214dc221891e823b197432d834911560cec2758f4507a61fca075c11d030a12f42b1814b0a1a22bc03e80eb18be110c0518d311e25047625e8563029614341ca8f0b115e01f4072811c830b12f42b1814b0a1a3dfc2fa8175046611044558c5f100e22bc0688c4d06722fa209ac55115661ccc55841338aa227cc5018733140904ae2a080150026048c1ea891f02d614c4022809708f104764748c74823300444f94115833e045409a8133022b004408c81a318ee045408e812b02f6061454e411d823a25920bdcccd0f06216c0c3411d822a046463b801102f604720c3c433048904761aa814b023a33343e487830fee20442cf8187073a0cc440189d51471061e17f830f03222a320bdc1a317160de40bd418583460e640f086e512560de47b480a7057619920bdc39905761f9c37280a70cca3da208cc011007a109c42d87830232068c22c4119807a109c42d8783002245b46668118826b068c54b41338506292a095c1a3002229b208ec01102330a0c51f4115834645b44fb4101816e0a2c18287d881bf128c53940db94fa214c51f40d7947e0a04513405985160c143ad4049a1820b2a013c4a31491004601380110092259402c401186ca013c008405989da0812027c38d0e690126013811d004e08141c380110b0a013a008c02712ca004406b829b004e04044b280590022109c42d8e5b12e20a6c013896500b2004408081150536009c4b28059002204045858ad3084e216c72d812b0d12004402c829b004e259458581011612109c42d8e5b12ee18ac1b18783030602bc42f8831009204946478b030e46325c58083bb095217f420c83e71609035e0d3906080b300440138965040a04cc276401182f6046414d8027040a0e1c02481010aa215b483c885b0272396c008836f00b209d454f8a7f1a5a457a02cca411486294c437907680230a6c01381010aa215b442d8783040a0e1c83c813510b22f8406d80d701be05ec08c8049099606141c3829b15d60a3c02c818103062584008418584ea25f20bdc29b004e04042a8856d10b6396c102838717c2037c1b28049034e0464265817b20ee1a240c2915f1579061652989ef116620f20bdc38720f204e4547817b118220f2099c32300921afc0928b2e80930a6c01381010aa225940c3818500923fc409940498536009c4b281010aa201240c38185034e2b5456b8ad306c22b620c3c975030a009c4b29060830b009c1028185070e2f8406f8a4904ea2a520c2c027040a01240d3817f870e2f8406f89fa82f70e1c83c813913e904ce0bf8b14823b09dc102404f8536009c0808205070e41e409c8be101be2dc2024c17b0536009c080855112ca0464024804f06be287c50c818b1441013e0138965009d012608c829b004e04042a88205070e0474146831b0266109c83c885b02621e0c8aa8275020601241b2883a8267109c42d8a4b14a244a4529411d870e109c83c885b0272396c5478a871fbe2a3208cc02702322f9418d890082330a6c0138101040a046413b802712ca282208cc387210a2f8406f8a84822b109c5108f3710b50236449889d1caa1e5c046409d8f060162046c19300b339543988171032a06cc12d40518c560004068403586f615ba013c035004e016201ac02700a200d40d38a10804f04641418051004e046408a808d013a00f2046c051004e0474046411980a2009c08e81a7011a00f411c8115872e0c9c08e836f02e60a3418e89d30f1a26ca04ec38120f204e4520405180a2009c1cb876d064e1acc3c4864b03de148c3b48fe50e5d01fe1398a7e80a3014403f8035141101fe02889ef00fe014404e838106c61cc42aa81710ada3f5483c885b00ca1e0c2a787910305027603f83630aaa01442b6885b0f06396c0c08e7702061a244598a43013a15a4520407f94a6014601a807f022a014203fc11900a30a0c54f805100fd02361938bd50dca1f9c32e865b0fe60234642872a823315542b9411583b6285a06ec1db13f502d655a81db158901461cb83650e69013e5838ad316162c241b185530315009e027807f004e049464c86bf216a411a013c07f009e00d40288371016a009a028c04f00fe0dc405a803500a20c8c08a85550ada216442d8e550f06046401e80dd140629442d982b3156103761918371016a04cc4f680dd13e904ce1b880b50aaa15b442e87930266216c3c183230b66061406e82b3145d06161598a828267288c520830b0bfe1c3c367818e82330c8c3cf89f5145229042d98a83124e1dc486089e4822b281c50f8a0f01bb0c2c3b88dea80a3013c03f8371016a00d412a81fb00a213c408a917101ba2a7413f8a3881bb13c42aa856d10ca205c42d878304aa16cc06e802305662a4a06eca7f150e230406e4115948627bc5258a5111660372028c5550ada216472a803d00a21e7c53f827f1451009e08e802702d2313c1a08347030d014601e8051084e216408a8e550f3e2dca08ac85910ca395440b879f13ae0c4c53f40b5851a0c6c0ce40b189320dec17d816c80ff01fc0278035016204740d38a9f1422290c10d85550ada) (ReplayFast.packedGroup 6 0x36e01380db004e0ca400c80b500360084213885b0f063dec20185410022159c25484b51bb6037452983630fc616c448b862b015e442206ecafd197e2c2a06bcb6d16de0f9c67b40b58042009c0d389ee8043009c0d380b50aaa037401080d706be0dec2b7806710b6396c3cd873f1565035e010802700a7159c259837b11f1008607d802100320f1c05a80dd00a6155401381a70022035c4a1856f10b61e0c4ae9155015e040c0e58d310e4503ee05a80dd06be00640108027017b23dc29580bd18e9037607d8027034e037207dc027034e28140138771004e0dac0d3801102ba27ca029c0b500a60064010855501ae03ea086c6d7122d03ee00c80271ef622fc01e80210eea02d402981a7157a19e47288ab310b2216c1e38e550f0625743cf9155015e2a3c08189a70d8e3e9c0e540d7963e126417d837a80a7009c00c81a71ef6037450240218032008402980b5004e15541968aa101ae263c55340d78a8223ec3b88aa3007a0eac1188a5b048e2a02010c02101ae03ec1408a3a81f700642a1802706d60044309911b01f61dc447b8d8902da367c71681c1137d03ee3098a2714f6180c25488f70ee2362471640d7804e1dd44cf4053804e069c4fc8053004302d42aa802080a7009c0d3805305022b82029c0270032069c00880d701f6184c029810d13da070430183111b5e0e946c8410d85022b9a07dc0270032069c7bd8a0481af009c0d38118817b040c0c240b580360a0450340198032292c07d80b50032035c05e89ee81af004451f40b58032006c5044019804e069c008801b004e035c00c8a1913fa15541968aab016a2b0c53a836b0a8e1dc447d803d1146211c5434019804e069c00c40fb834e009a00cc0d7016a009c06b801b143200644fe40db917e00f200cc555065a2aac00c877b0652036c0ed8aa481b715541968aab0c96298424f8ab481af009c0d380db004e069c07d810d01ae155400880bd14061d8c2b6885d0f2616344f640bd999a1e0c42d80bc81af004406b410d81f6006c008819c81f703ec01381a7004e004400d818b0652077c1ac877b06d60044086815d93da3e140ae41df8aaa1dec4f9832d14e200640edc6070dc61cb20c5c8cb0f06216c7288a1681f7009c0d381db01b7036c00d801103be0d7c07d8555021a29ec0c58a7c81f703ec50641df803627ac2aa821083b70664008801b13f2284c537835f021b04340c241cd83820c446ca41998332009a0ceca0d143e05ec4f541998ee2267a06dc027034e036a0aec1c11b51036e01388bf02ba036c01e86d9084e216c3c18ccd1409057601383291201036e013815d117e036a0c7cdc11c063ad46b740db802200f4213885b1cb6036c4f9415d804e0dac3bd8ed1071609dc09b407b80f605720c2c555137615b20a6c5510aaa2c420a5c55116ed050e1bb88c8804f050c0138a428287009c4e8411d8d2a1632013c11d0506006c5048555004d0476141801b14120e040088a3f1002219440b839d061a288a013c0270add02f62aa856c806f02f401b40e189320384251811c82830da4584412b82860a4a08ec2fb1749045656288b9158503ee0bd884a81d70a2c0ef879e81cf17fc188870f0e221b4416d851d0c5e19d2070c4a909462e6a053c1790295018618081cc806f0c840a6838f05ee00b200dc1a317ca067c00d403583c21a9440e401b8ace006c01a84b306f619340338e20806b006c0678565022a05d400885670a8612cc1bd80a7006e00d41e7811d00c2039407d89150332034c40e8bc90526130414b853709d2111c707859b0eae423411f40618aca04741cc8c7717ba038439c8935086e08b41ff80ad22b211144554035822a03ac01a84bd115d00d608a801b0a8600dc2b384b306f6029c07580fb01ce0394474825512da00d40258bce806b03ac835803d103a006c1bd85670966033c7088e231a0e349c2ee803505d2184c6e2909700c100d61bd8551006a219440b8011030903ee2b28175127214dc26084bf122a0f643f940eb80360dec0088c7701c200f40a487390aa200d44328817030900de00d8567096604542a1803701d6039407388e90f5a139c0ed914281d731dc0c780e0806f045400d856709660dec01b80e501ce23a427586bb0d521fcc40e80d317de004408a84eb1c1e08fa01bc1150036159c259837b014e31dc5ee80e1007a05240af87390aa213ac01a86bb0d52216c3f98783006e2072053c76d1c5100de44680371cc621e200dc1a3022a067c0088567003615ac0758c7680372f94008801b022a159c0a0800906f20e642b2817501f6038407280e711d206740f0877f05ca3d6c69880d31d52223405381cb09820b8c0958f5c83c31a942dd41418a82159440e88e70d4a163c08e84eb09d20f4c25f87f2823b045c0af88ce80372f9408e80090732159408a801b01c2039407388e9033a1aec35487f3139e22ac1ff8141078e31d421a81db898226d20a0c565022a006c07080e701ca23a40ce86bb0d521fcc4e788ab002204740698e0f0ace12d40a083d5122a2f241a38bec828322ec754401b823a15940ba81150a82006c0a4888d1906051c0a0814b0a6221b42fb84bf0fe6066413541cb97be3aa20cec54109d213ac260819187aa233a07dc54102ea051c0a080fb02963ca41a68531045a23a449a83d509d6279c6398f1308ee)) (q (ReplayFast.packedGroup 6 0x3c36c8551001201845a786e7156a3c143d48a6101aa00da00dc009007a023c00d80df81ca003a030c6d90aa20d440308a86811f00642a8800f011e039436c80de81cb0a1451d408f8aa2003c1a880090eda023c13e8a0b00c2195452b40df857a2aaa007c19f023e014c0a6800f0012050c00c88ef01b72a7c15e8a92801f047c0298009001e00f4059ca9f0db22a5a007c00f003725fc00c400f80a6075404789810ade216472a800e8013002400d8027850a28e200dc053153900260a080db01ca002400d8027003239e4344854d0c8a0dd4187835101f6052c213833110b621743c187f50f260aac154870d020606fc367824d103a02bc1a48c3513e1009e00c800901b6047c01e801b06a20504072842701f6052c42d837d0f0620cc4a7854306f6251c1ba81750536221c05989f5150a2a0c01391630f02040c05788751cf902ce1138bed06ea0e640ba8edb0165006e00d801902261532059c659195a1d4a00dc053023e00f40a080db01ca002454989f7084e006442c885b10be21743c1883310ee1e4c8b187810166037c53f86d3060a1c343498053152627dc3c080b322c6041408481030a86251c1ba84a7023e00f40ba829b003629644438a9501be29fc01386d310ea0d3a06fc053152a10f425389f7118e379c06a8a2b1d4e039c1f5851a80371fec74d855100a610fc00d8a7f1bce03540cb8a9480370a2c369801b0d161c3206dc0db084e21743c980df02820a1408e817b1465037e0a080db00a60a6c213885b0f06037a0a0c19f01cb047c01e80e50aa20c3c1a883b3070204d61428a0681cb04d4004812b00a6047c01e8a93084e21743c98141152e1a540724141884e21743c9885b1066014c2a5837703be2a5405786050c5628ac3a986890b1904d6095800900a6284400c87a10267231452c412b80a63b8a08fc05b0031044e00480530032109c73c885d0d121e4c072c58d1455037e22c8a96801f044c50840098032002402d803d06d21b6400780df11de2b0a007c00f0032002402d803d06d2037e2a882bd1561003e00780e50012006402d803d0db20da41ae8a031586037c0f08565084e216c08687831cb60df48b181830e7e39dc0bf8103015e18ac34481490256064464b40df8db20da406f40e581ca067c00780090032016c01e83690aa2280c533837f021a15b2072c0090032016c01e86d906d2039456188ef023d039600780090032016c072803c823f0da450f8ab114ce047c55d40e58db20da450f8a0301bf23ac0a0400f8012014c00c805b007a0da454e400980322b44099818b00a6016c2b388e700121b3c01e80df061e0d44213814b10ba0df43c990ef0e1e17ec0078c130aca2a3c09a8ac5157a05246f3812b087a233c06a80e51d4e0f9c55389b510f9003e099818b044e037c187805300b600f42138bed0ace239c367885d0f261c3434490ef10b61e0c1a8814b06fa067c2b28a05151e2b148b18183029204ac3788103015e233c470800e8317016c01e80df06a203ec534413395a2037c02d803d06a2052c1c081e081bf014c54f40bd871a072c32e81ea80a7006402981530266159c3b88189096602f406f8e28826700641b3804f00a602f400c80df00b600f41b38a7d0ae2216c0d38cc7026502f60d181a70ace062c3b880bd1315072e11383671d1a31bc2a4418b80320d9c029804f0a9a154414d838d0ada216c42f878310ee0604328818b1406331c568418b8a9a0da44a18a3b140a17fc3c08ce90ce90606113869a82ff2a341b48a8e823b27f4501811d13d9036e2a6801880a705fc02980da82ff036c05ec771031202f209bc565065d036e0d180da820f0e0c0ee40db834e00640f780db00b600f409b836906ce013c53340db803207bc06d817f13d5036e02d803d0aa2073c083856f10b6060406d8a0c8303016c01e85510ade216c72d900f0d120d8c3c18181053632fc0f089c9053a072c3ba8329031636520e7c3ab11ae073a0f7ca69157a0eac51041e194420da450f41df8a8a3ea20edc65b0d4a1e3c39441cb8aa2286489f88ca81d705c4075418b86b60a6c0df8cc316ba062a0e0c28b070a0b820cec6e50e59066631f8639138902d68988341016a0ce437281f10f162474357874e83170a9c8b141859126106a0b6c6e91d7624ba0aec51f092105061c084270f0a20f208cc85b10ca04343c18817199a167c5cb410d86b6216c3d7886481f70dfc0a5409d813a204206ec7551185036e1918bd680f30c6c03c40a7814e247a061c31b0185035e2ca85b4816b1b7c39e402781fe0a62010c0bf0451006e1c182dc8033006c0108027034e02d450485550032120c3cd885a8033008400c8a46816b009c3b880190ace262a00cc0db0aaa02f406b80b5003215040108a53148a0bec1e384990ade216c3c18e5b0219036e00d8021141102f601380190a8202f447d803c817b009c00c80d7016a006c0108011084e216c3c180db01ae02d401380190042004451f8a4506b602f206dc54115fa2c048b188f7078e040c6b140d7816a00642a0801b0042036c06b8199007a12f406e85550ada216c48b8a5281bb004457e8b0b160a24ec58440d7816a036c00d80210022066406e842710be20c442d8e5b0f06100c0088567095212d452983630fc616c431580af08f6121c1dd89c901ad037657e81411615) (ReplayFast.packedGroup 6 0xf7201aca7f152e2a7c4fb881f14d9009e1cb91168013397c2e7887309b611041ef4007834e02f41c680bd000e0d940268940800f009c0048007017a013c0a18149029a277c0b680b9006a011a05cc149009e013405e800702860534348838d0ac21d9c05c86cf1ce2435c11740358a8623ea013c007009a3c1a003c03d017a01340b9815b009e052406e814d028e002401a879f02da1f4c78687831cb6011c807868912ee18ac2d880af000e054c7468026828f02f4026831681bb00f405e804d02e6056c027814302920a6c451800901ba011c3488e711126395418f8143028e3c140138b330346052a06ec04f028605cc0ad88a3001202f4026836b108d013602680bd82e606b2026c173009e052406e800902a6009c02680bd029901360a9802701ba0024026814b050202e205ec14305360e243b880471ce222743cb85b1017202bc140814b074602f4095818081bb03740a9c27b01710376013838b05a205cc0ad804f028605243b880470172054c0a688a313be39c4140803d02da22740a58561076e12f43cb8367044e253406e85b10dda02bc09541538172009c0a982810295068e11a814d01720c446fa81cc82e7068c02d404f80b6068c027817302b6070409d81468383013c0b98149004e016c19487751666051c3e5814a809f013c3ba81ac809f06b445f803d071a0ca40ad81490462192c59980470296013c1d48633067a053411b816d0d1a076c00485a504d21b3c0ec81c0846f3334741841a8463009c13b814b06ce013a10cc07d2045083619c826c815702ac1a641f1a12e07c41068d048187030c10c8b66845f17fc188870a84331cdc0618b5f0d322ce2107c20f041608646d5420f9bda083c6c9422b871e0bf2114ccdd00ab2cc402a9176844b18fc60f42238096221210ec489113620d4318849d220e10f444e879702de393c2678b94843718344728612840b190c10242118c4611f2106c40b1a1908161e48f6083f7367c8858f8719c907c620b89b683df271487340e3a296038a0f5c39311e907a619c8bea83c314f432041df9ec602048a141dd86363d5a0eac84507ba397c5f441cf847620420e5c55f0686089c115893f216506fe1fc90e70be230ba0cfc53d1371034e3b980d2832f3bec7c489c280cf069450440078c56052c0038633008e0dac5f440338b861b0a003c06709c605cc31a814a8003001c019834b067e0004315824b15b9064e2e8823f0cd619cc72341919b0e080466c418b8ab6064a0c3cc270f9e227c647417f8856012c1f0417b897a14f42ae8cd11086194c29b861f0e0627144a283ed0be2402a004c009151505ce0048aae82db0024560415b801228720acc009173d05360048a78829700245274149801228020a3c0091571050e0048acc82831d7c6c74137940629ec5618ab104462b42099c0a31d1504ae1138f3d1cf9047e28690050a1d003e37c800e823b156c0b6411b8dea2fc208cc5c11f71044e29e87790afd04360d286090762044c086827b146204ec503411381f628940d5828514b1043613d8a2e81f71dcc07d8105872e42ca07dc7ab225902e60048a36813f0d5c398888b0f8e0a943f8880f102218b43188783184e042414e8805013e02e43d3827d044902761c08355111611b404e880e81cf0f1c42b874109c903863be89dd08bd02163aa80851389037e0f4868910c20adc71b40db916a036c70f84131c05036e20b913881ab15843f240c381862d843488b3681871a3c34a8b3a80c306a403040b38ab205c4058c731101101860d3805b80122a6c0048285146d014e78f88d8808f002456740358012287456682731515009e0048a6480230fdc288400f82b6143a004c00f001200441cb8bad006e014c02d822706da159c01380b302ea159444880b1064e011c0938915119e051c4d24027806a003c0048011072e2eb401b854d0b9a02cc0cf842710ca205c0308027050a061a059c009002200d4007854d084e00441cb8bad006e00442a688591caa01843cf813480c30a145144035801e00240088397175a00dc029805b044e0db42b3803502ea1594448806101620c9c0238127122a317446740b18efe239c069888d0a250186004800f00220e5c5d6803700a61734008854d084e21743c98a7f153a25e4515403580a6159c01a81ac806f0db418d815901860a3481b8851124500d60048011001e05cc73380530a9a109c42c8e55003340bc5084009803200241428a26803710ec490401980a60024536400f92a225940298a1100a604ca004c01b006e00244a882bb001e0a6c00c806106a215342a8856701661b6415e80d5006a02c4143856f0c56216c086878306fa458c3c08661150503562138fbf023102ce00482bb003215342a889430ade219440b8928811f09f4530400f80120aec00789fb13ea176c728403780a6006400d800f00120a6c030808f01aa133405980190a9a15442b380db0a82038414380370add036e00c854d0aa2036a059c0190166153206ac053001e27da047c0530536002400c8a9f00c30e643b68c0106ea195c12c86dd026d00de42d862b0f06245c3c085310665006e095800f833e006400d800f00b623bc01e855100c200dc1bd856f10ca205c1a88957061a0af45174061803600240a180de806f0af450a401b823e00f400d80190db2023c4b4811b1432)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1402d857d0df6420c06590d51d7a036c00981d481973c1c02d828b0df6420c3a287410afa06a40a886d502b214c411d90c9054a032c58b408f811e2a5a152c02b00510a2e49b8bd90c9d08ee02581d4829312f42ae81511efe14e418d879902ce0524147417b863605944e982cb067233ac2f0409d950e29ac11b8a8e805300a40a38a9280530a14517402380b62944014803d028e290c04e81a913de0aac0bd8a4b0ede294c86e8ea1113e28fc40b8bd9004629020bdca51005200f40a38a4300b606a44f782ab00b605ec5a08a53148208ec2cc409d80b600a401e828b149629440a38a43013a294c7e781a913de08ec4088f070e9a2902145ca51028e290c04e8a53005200f47838a41036b0df4660409d828e00a401e8a5100c227bc0338a4b00b63c1c52089df147e0dc46678be480cf05ec02d40298052051c521402994a2016c014806714a604645048559035227bc002809d0626288a033c029147e016c1b8806718ca290208cc1a500b5019e0148a3f00ce28241cc811880cf294402d81b5035227ba014ca5100b60c3c0d4802914821b4c14582df00cd00a64f78a51061e0d6c0b7805b034a28242ac83811172294c29e855f0ede11bc014857f0d9e194424c86cd08da203c40988171d361e4c15281db148e292421e849109e632ec29042f5944602dc4f640dd93f602d455d8cc10612037455a42f1844e185413342e782b6385a166ce0b059a3452172c64f1c35073605581cc85c7159429b42e1850a09ea16ec53b11110af62f386130c1e3df401782bc85b70b4c6c042d99a2a0eb4166c2391c3906262f18188859337ec68382391c210b067da90e6857f2a7413e8a66857b0fb40828af283371afc0cd42bb8f6e13742c882b9855e007475e41c59922071465142b78afa036a159c76f02090ac680890e70ed502ae0558536855f164c1e9844685570d541a989ee855338e40e28e28854f382c71482551a290a960df870e853b1ce4690896c852f05642be8d151c3a091c71c427786723f22119c54111d908be0b480da83af185c27c414d829a1f4a0dec9a11c4d06de8bb913b123106ce25d87da825f0b0409741998ee604120cac55d0465013e02786d48313303c16c8fd88217004c1f040b3852e386a050c4fb1e1e2eec3fc40538ede0622002c559070205c41ab87311fbe014c05984bb1126227408581d71caa06cc3cb879d032a16c405080050896418a029c05321b904767a68c6681cf1714788407f878e039c05384e5088202543b240598abe016a026c05b0ede016401e811d152601346298c6500fe2842026c059007a0a64265837706e201344fb411d80b200f408e837706e20dd44fb8a6d124a290a08ec05b00b200f425d81bd18ca0e6453f83151421016602d8059035227da080c11d1529016602d876f1e0e29fc02c853d09961bfc08081b70cf6066411786bd09c106de02d876f020206245218105036d040602d876f1526040412c81051422124c52c410180b61dbc7838a7f00b214f426586ff0cf609dc11787510d7a0dd45368101148509de33d86f500b61d2432c8ccf201906de13b8a5880b3016c3b7853d0abe1d2c0cd81b70e9e29b44fb833906ea1d9c5218059007a3c1c0cc8a7f02022a4a02cc05b0a7a1dbc3a783751486157c19c8767036e27dc0cd8a6d0e961f1402c80b714fe1f8454942998d121a543478a6d03362a7a0ebccbd03ad0a5e3ee8e40852b05e40bb89b4817302e40df8a388527012c023428f8a7236f2146d03511420caa13dca2b04f62962143c403078509d620183c084cb100c1f740b98c0202e2131c4150171096e25080b884ab104c05c424b882202e2123c40f0171091620680b8847f102c05c4239881202e2118c407017107c620280b8838b105c05c41bf8bfa02e2075c38501d506ae0f88e16830306040d5416d9d6e05b2007c561001d067e05a88a8833b02d40df417b8ede05ea06bc5a301ad05fe2e2817e8337067c02d411b8ac2046a08cc91b00b5002e009800a81c7406c8b480da816b016c0d4805b116222fc05a8be501c6337c258853e81c722fc02d80e3016a21fc1a183391162229c3b982310ac21b945f2819b0902046425880da823302e424081c5023212b20cdc21b0d962bcc11c40e380b621fc1a28773046215843728169010e06740cd85250a6212f42c140b580b6043402d87730dca1c9c39680e31162229c11886cb02c602d2071c05b10fe0d1445888a70ee615843728539134612f457980e28473405c393423180b61b943b98231057e043445385e711623fa2118c6e50ee621fc1a08339114e08c4193872c846304342f3860f0d6e2372117c751180a1d2a10dc4bd092a3dfc0a280a683e70c840f941f19aee13d471b41db8956016a0e7ca23050628aa0e6c6270a6d0706280850701a106b65b589f28343068450f41ab9bde19ac6ee41a78436036e06d84390171068e05c861301b5060e25280b8830319cc3348dde82e714f402d416d9fe63fdc133415b87ce02e20acc43703e202e20a9d0e90171016e003805a829b15041b187831cb6245c0c189770a62242a05cc14719f202e20a5c4bb109d05262ae84bd047a12143d640b9817205620a3c1ab000d050e25e8ff481bb073c44540bd9c8638e43808e44817306ac548404f8a4a2c82026ca97101a29b2023c3df19b6) (ReplayFast.packedGroup 6 0x44445f2401d803a238408a80ba815b00d4031808d01420a2c10b826f01ae1efc434802d015a238410f8010815b00d4031808d01421efc01688690516085c13780b5015614c406b8bd9023201840648323108a2f8c4da891302cd02ae031828b014f027405340a18242049c165864908820282053c0b5051621a4016850d07e60bfc309884501b5027610b81791cf502361458063042e09bc05a80350b921d040468f830c9e3dbc36187bf06da130c106815f029e0b140e480bb005a2c9c04980aa811b0a2c031821704de02d43a085c9097a086c37a8f5b0f7e0ad409680a70c2601cc0044063816a0a2c0468063013a08f2046c029028e02d4056808d02862a5409d8a5902363e720a1c147011a037405a80351eaa2a7206ec029093a2a5204ec7410c9a0cd404e408d80c245ac05a82df015a0e04030808d15762af41d080dd14e62f64542408d805202b424e82df0cde193405a80350c560a2c0468ad1066a02740318f9d1ea902761458142811b127421e855b06aa0e040b8828b0d4225dc5ca821d08d6040c31d84b9011a0eec043829b00861be404e42ff8516435404342fd891e05840ac41b59422286450f8a21036a283a0f1ca1f14421a8411b81b5020628343338a0e822b046c076406397a2018c0b9826e815b051c08c8a11023204d204ec855013a078c1be8114808712f41944035851600d410b826f015a265c056803502d2036c0ac81a308c6065442280131d7a02b40b480db006a068c2e5815905160344261805d08ea17e402140ad851600d410b816302d2046419582fd01b6056423185cb08ea0f2c1f98279005a05e40688fb5098604f402e8621015a3bb407642fd82c60a2c01a821704de1c942e0882e841b0a2c850416782b2036c2e5805d042e0a2c231827908ea0cac1f983cb027a00b45c68621015a1a04076403582c6059c17f8119028e0184145820d02260bf419083270c9a08d401a8285013f027c503420d85be0832195c7b1191108360b4828b041a184c0d180db2122050e1408142841b058c0b4833f01b605642e583f30c8e187c106832b05020c141e78b8d1f690cae326836d0b96191c3108c30841b05a419f80db0b96191c3108fb90c9a059c08c90cb059e0f8c7d2832b041a30c2195c147000e0caa19fc66f1f390cf67198e23047e386219dc5c3005e1ca2199c3311bf637e411f8e0286630cc470882311c3d0cc60f8824b1c2d02a61058f7280b702a402d423b8476016a15bc2b700b50cbe2c4805a81bb037402d42dd85ba016a0f0c1e100b50ace159805a857b0af402d42d985b2016a149c29300b50cb659a805a809f013c02d40a18142016a08ec11d00b50a3e147805a86533b9c02d4195832a016a0dbc1b700b5014e029805a8333066402d43238ff2016a18fc91900b50c7634f805a808f011c02d42298452016a18cc7cd00b506760ce805a81a7034c02d4205840a016a0e5c1cb00b50c5e65a805a832f065c02d410d821a016a089c11300b503ee07d805a820b041402d4315a25a016a189c3ad00b50c461d8805a861f30bc02d430d87da016a185cccf00b50c26633805a860b338c02d4301915a016a11ec23d00b50bf638b805a85ef26ac02d42f59346016a174cb3100b50b7e29f805a859f45dc02d42c79a3e016a157c8cd00b50aae7b0805a852f3a7402d428b8aba016a140c53900b509fe3b7805a84e31dcc02d426f8afe016a11cc57d00b508ae2bd805a844b15e402d42238aee016a10cc57500b5085e29d805a8423016c2be823a804f009c02d41ff80b617cc29d8905042204f2021c0430cd619cc71940439a4e07fc6e38e2b008634220ffc6691c4507b602d853b0bce1754725865e816f00a401182f504fe02dc4fb41dd80ee408a0c1c1830051054e21a8152838b09a410c826683530a5c02d41a59082016a0d0cbf9033f1c940fb417b8e4a30a40ff8217040208e46da4157938a086a0a4c02102ad032e03e8ebe815302a40518e9c817b0a0c0114007800e3c1c02a81510eee26ac5ec86f908be1df41f8865f017a05a40f6890315e615f40d38cc304de075205ec45f02a225bc3ff4007800e067a02ac05b00aa15f40d44055817a016c0d480cb126e05446718b3500aa2cc437d8eb102923af42d0801d02f611740ca417b966245dc02a855d038902f60d480cb0b5224dc0a8805b017a05a40bd86eb0a221bec2588e43044a215205ec1a902a2077405e8281052e0b64061c22321c502f60ee81a50352032c49b815106360a2c155823b052e347c61d822b1f8a3af410a90271f4a1bec0618271017a06846a142ab9d86144416c85c50c210a2e1748be685033ac43a18ebc83bb06a403080cb126e05440ee81671f76184c11d82971a3e3ac416341dd8352032c49b81dd0c26004c115823a844b0894813423b9a2a0eb41318e388457347c61d90e3204e0a5c75882150186390a0d4c1a908bd07560118281039d06a60a881a902d21baa0d4c05b02a23ac437c81a901b6338c0ea82cf1d7a004c1f0877d04562bca04fc38102e228ec4f6809f144d07562f8877c838b1e1c1ef82af09b906a649b861281970544783805b0aba15f40658ce321e21bec86a8ebd0026420c004c0db0012068e0e28bbe81973c1c02d857d0aba24dc0a880cb0a22143c75884c305f20c6c0b486c90b9e068a065cf070516)) (q (ReplayFast.packedGroup 6 0x3462d801d1bb10106027802b001a08e401a816102d205942788423098a26d404d80411ae20b4c6ec4041836201bc2f28265104a0b6c6a68d6d008203cc27b404f801a08e40018dd2803b089400e402b801a08e40018dd3001a08e40b0802b1b01007600e8fb4805706c40068239006a05940b08169023213c4035804f00aa357c079802b027e1f043f6805f150a39d404380d9141d021e69a8eb51a79017e309860b0676186a027c06b0362003401a816102d205942788423085a13144da809b005635346a88d570bca09944158eb480570104066400d800600d40b0816902ca04642788011001a017c0438e211b8a354c6b9810f009e16dc0358c6100560292043c05f001a0044001803502c20594278808d0142021c6ad8d7b1c7601ac2db844f0149021e0b08011010e13c4030816502c200d40018011001a017c04680a100d6029c24586631fb6356471f8511014a16bc48940a780d6177c0d884490056113c0998e8b1ab234fc04d804101e6097c27b87e903cd029602080f31f8e09d2046c00d0022000c04680a19b9e198c6e8408d801a05840b4808d1bca0b4c6bd408d82d20584008808705a6198c6f140878cc635e203fcde905a60b546bf405f801a0044001803502ca05840b4811909e239d4027824b03e2017c03f85110c160cc203fcfdb0915017e7198fdb1c31013e6e28e231aa635cc0878d3b00d6177c079825f0fd604fa006c161001a3f6c027400d802200341158e291c7e19b471c400d80be0584008800302d201fc00682f91daa043c546407f851601fa042c28b0a4e14b403fc75504dd017e001816102d2137c008800d09a2043c514400d8ce619c4718400382ca05840b4806101160154001800d08be109405a8f070022010c16f8bd90eaa035432782c301be04da006c16101c2022a001c16502c2022c0aa8055136a026c14a82d1006a05a427880031ab637946bd804101e6003421185111c3217dc036805e801b13c40088e231c7616dc227827510361eec09f806d1c3210940c9400382c2022c02a8003084a108c008848a80070584045816502aa01544da829505a201d401a804302d201840a384f10a22123c7eb86cf181617dc17782eb0de612e48a4800d000637646a6806d0bba019607980639eea0992006c22d0146016c68d80b721463d7c42a864f1af9000e116809b00ea000c032806d1a72028c02d8d25016e428c7af885505c9000e168805f1aa21774132882510523a5c7638f6b027e003400180f500c6351c2df85ab050e112403f8d5d09b23ff441f85c90bae075c6ac407f9a8e1a2415082cb038e08d406781ad1a31018e828842f0472357a02fc04101e604fc3de8f6b0f6a13dc414861d0b1606bc1328d9917b6386a01ac16102d205942788dd71ade353c079806300fe022c02a805f1bf200d40368e07027e17747b5882904c901fe0b081691bae018c0b28d4f1ade03cc2788dc100d604fc3e087ed031e3f6c6b7902b1bf1018e6b782d105a6022c6e0405f82ca353c0b08d6f02d2375c63484f100be0894211805520fe007474a8d971f6a37040fc8fdd1c11017e01a80111bf6381c3318e04806b00d40228313002237ec702805f207a19b4701405f82c2013e2888755009d00d601a83131bf50176103803a806b1264008847b0549007629882fe802b08c471c400782a2165c003400985020a2c00e801502ca057c0918f7f065a17d401a8613034600247da80db057208a201ac01502be0cb41458f7f024604940b2801d047a00441f988e9006a036c1e68084806b05e42fa8281211a0ba44f381291155005600e823d097a004416783290b9e00541e78035211a0bd4196808510d100d625e8329002a0f3c167828105160bf420f83f3006a308c2848b8d02d6136c222898905be1e6201ac2cf097a0ca42e7801505fa0fc41e7801d05020a2c0088061060a21a40bc84db088a0294455813d0d5a19fc01a90ab032500d61458397039a0de4661824c802b12f419482cf003a0a2c3098293051e0bf40d180150026017c26d401d897a0a2c00e8c7d059e0ca430983d504360bf42fa90030011007611e84bd05020a2c0b2815f024a045c7bf801d18be0f1c03f89e701b5007614581650c26068c06d819507a611040ab4011851602d4031808d002212f462f8807059e184c06881650345004603180010c8a02d40a381d48003051c03180010c8602d40ea400180c60a2c10b826f016a000410f8011003a031401a8fcd0a220c8c0b083cb01ce056201ac0630026005c00a80b50be23af44da83cb034d0076031828b042e09bc10f808d003a01742618ecb014d0076031828b042e09bc10f81191f9a142c288827909860074434401180c60a2c10b826f0002087c0468119004e31b4076834100421a1c470808704f200d405d88690021021e031828b0a62118c7e680870bd6036a01ac00100c60314145821704de087c636834306720c8c02b8248800300d403186491d0e110431080a100c60a2c10b826f0026051c3be806106f202ac3ac8001073d02ae0138be48143051c1458063042e110413c877d0c4201841bc80ab0cca01261cb8be4806b051c1458063016a023401a81190c5601843df80d7014202ac056801d1d0e03240768eed0a0604540b28048822b05ac0818023050627dc3508a9e819319243108e87028e) (ReplayFast.packedGroup 6 0x9a41ca8e74806b011401a8059063900d60078045005600d401f85c5028e244c04c87610143009c170409986220112049c147138d0116015800f006a00fc2e286130c1e17b40cf8088806b00ac00781db006a0114049803d00aa053c27781db0c2605ec16640938056076c01a84f101b101160ed8035012214440ed80d8806b076c2e2860f0bda07dc0ed85c50c1e17b4093402b801e00ac01a815908d2054a01ac1690056011400787d100ea02640ed842f08ea2424338820e8057003c0158169006a024c0a08213203d024e0158169028236840fc8dcc806b00d400781db085e0f24015816903fe24240c0820b1b5900d6007802b02d2024c03a8099009602a401a4093801e00ac0b487d0805705640ed81a8801f03bc04985f901ce00ac050800f01c2076c08b40ef8142039c1e4802b001e038404981db042e04f4220811701de11f2073c0a1001e038404980e70bf21f440ed822e81cf028400780e103b6036c006886681c317ac20e8297055611044698f9c801f02840ed80e10126003c0a3812113c2045c04185f903e60752070c147014210742f5800f0126076c10b80e1027a392c30680e701df00447f940e79fb60682070c60903a9003e04980a103b6085c06280bf01c203bc2f588e10586392c469813d01ce3fcc0078e9481cf170c19781e10b863f6c4a980e681df024c077812182d200347f987d081df038405081db01b5038601580930142107410b80c5017e0f2423281211fe62f1c1e380ef07ea03847f98223042903be23a80a1083a085c0ed80c5017e119409090230325024e050821702660f2c27d809308ca02fc077812185160fcc38440ef826613ec0498475014204b409081bb19862e4c1e4858101de04f47fb81370f460b8209bc569064a18640cb40ef83b617c40c94093826613ec05083c903b603a41f883f5012503a610b813d11c203ba049c13309f6028409681211726330c1e5858103b63a948118955064e04640b18137183a03a4049802081d3051c074826b05c104de0a38217135a2224146802c826702840ed812d045e0482094c217025104b60ed82170bd610742e3813d025311047258bbb064504860a380a1024201dc20f800d02323fcc0ee82e104d6016c07441218142076c06d858118550286090907f01410486094812d001a02860908129014104b6758901b20d104a67588fdb0bd6183c2e381f7024f265c5fc412196520482091c1c1218d04860158eb10405047e135811b828e0b8208bc1fb076a19cc0c8403f886200fa070c2171d4a04f400f84411831007607081230516007208aca7f02722842087c7190c25042e21685e900e6183a07ac5951919039e42a82f281c30a2c02183d5003b007410d40df864e184a06cc239047645a416640d78c2605840ef876081ab0a0448b40cf8232284200ace1d002a382a066c21708f90326145811e816f051c00440ad860e29fc515830314d9029e0538217061102ae25f867b063d029e38f828106110296245833c8143084406d407180e206da04dc2391c7d011e28280a10bea439c04d8ebd0026011a050c21708ba0b0204dc2bb0f0d02361fd83f90b22042a045c5e70b8200ec7d040899c5234541228e1c810f0654044407f9c72382c1258e2880e700bc309406f9d620bc2036c0f1061901ae68a8e3904c6382a01ac0351bb101a613e8a2480cb003480d406380b209ba02fc2170612184a02ec1bd04b60afc50b86db150900fe164803f19fe07c4682404f84b628c201fc2c9048a09546fc403b81f6184a01acde10462375a00ec28b10d2140c04e400d82ca0584001802b065a144424784c50a66130c006801d006a00ec21489b5002201046cc8dc30b0e35440458c0b05de00fc1688fd7045a0efc79a8e1a808313ec84f80bf05b900ee01a800d0006058401580550116370a01ac01d001a000c0b0802b065a05fc025816902ca00d46a5803b2132397c1658dcd1b0a0a7c1098a2680770584001802b065a05fc0068035085200446e78dcd0cda371201ac01d02c2000c015848f098614cc288832d02fe1314025816902ca13c403480750116302c1778099005a0b447eb822d01363cd4165803b1aee355c6d0806d01e600d201dc03b1a8e357410982a11b6100ee2ec803b1ace35f401f83be807701b4032401d801a000c0b0802b065a05fc0b4816509e200746dc8d4d1ada37646f0808b01e601b42ec82d100c500d67e181af007e1eca00ec00d02c205a402a808b1b710036001802b02c205a40b2800d003a3762015c04b00ee107c04c401d80960a2c278801d013201cc03b817f1cbe35c46a88e170f86386a00ec41f0b0e35c422a8d50801b000c025816102d205941f2832d02fe00346b68d77040e007421480111ae619b46bc401d9aee35b41f2832d028e015484c8e5f047e06e41658d7308a208e4397400d800605841f2832d02fe179403781d902ca13c400682d3003a099402a9099005600ec02e81f91b4100ae35a8a28803b0b4c0ec8829105a3dac3f7813f03ca03cc35a400d800605841f2832d02fe05a46f0800d085200446ed866d1bc500360bf8de1047e376c11c8dea800705840b48035001a08e4015804f0082000c1188d8105a6017c6f04003808205a40b080030056013c03f800d00d60b4c610801d1ae101ae020816902c2000c015804f00fe))) (q (q (ReplayFast.packedGroup 6 0x31405f802d136a2f8c01f801d1fe6089c0e2400b80c2046402c8051013a008418881db000e0e6c4da803f004e002c016808f07e6020c4468ecf0069002e0ed800b018a004423d405180b2008418e81db0a620b0c1918643018a031c05f8099005a2074047402180b20c741e483cb00c2008402880991dda207404783bc80a30164010806100fa118c1e583c9042e021c04e808f0059008602c807d00a201641e4809b0fe6089c18e875d00c201f431583cb000e014c18885330986098401e816d0042245404b409b80b20c743aa807d08c618f410b865f215617c40108ec501da144426480868133087c890407d87960f240ed807d02320264030808e813300b405d80a305b9023e0478027804e0072047c059000e0e6c188809500a61f7c0f581b5063a076c3ac821f096e00f40028227129900161888053046a0014003407d80fa1e8c00e4005873609f40478949057e00144f8407d80b20c743ae83cb03b602642f8865f01360284065807d1e860332050c05901320f2c18e875d0be2197c11380bb07e605b204dc29d122a052204cc02102320262010c31103b600844da87608133076c04c8f431d7e033204cc31103b602543b04097812e28145628ad1022229f204bc8550c9e0dcc39d889f102e026404b85a6813327ac50186cd13e5025e11a81e3046e001453d4055800e0e6c13e82bf01821b6c52b400380b20c74001401d92a2001a00dc27d14bd001e00e801b00aa00740a3801b1e0e09fc54f86f900c227dc04880071101006e02c801d028e28ac00486a30de20acc54f8731152a0bdc07a859d153a17fc01e8217012e076c43383bb078e2a5c25d82991946328471a84d50cfa006c41f409787f20b9a00ec147019e29fc1c2809703b62a5404c80b5153a01840df89f7003a2a5c0268299153e403c44988991caa1e4c16b818a803b076c00680b5003a0cb430982390061026654a803d00c2056c4fb81b3152e026454f85ad03362a744518a6c81330e1409c879d0fa6035425c87da812f29fc1c2821705be0c240308a9f153a27dc04b803d04e604e43ce814d152d025e03089f705be2a7c10b8309153a29fc05b8a9705323f7c44c879322e628aa020c0410005024e12d815b02ba13f2034c16f00d102460ed82fa8017076c0054089885e0cca036c27100d9021e0ba82e280ff05cc4d7407b82e6251a03ac6a5062901c613f82ec80d70a0427240698212041a032c0ab0df9018e1ba805f8126073a02ec16509d5016e00a872e807321540594015802a067401c804b82d2056201cc039008f08e4022c161000500e60ce8015035100d6170806904f500c6145821704de000c11d850108ba32e429b40158e4a058c001c031006a000c0328014800700c47ed8039006a00c4001803d021639140228e1c807300d403f8e2900be060a01ac031006a029c006901b1c52387411f86131c7100d6018804b02ca05a401a904300ea00e40fe848d0c52002201cc2c71d92174c661800905221ab40e9403580620894006821902d205946c084b108ba11a480d8047058e33ac2658cb91c3a357c6f58d2b1ba600d4079803910c6390c3f482a304a5011e018800d0962406c22e8225007a08640b481651b02016c0bf84cb1972011c01a8e4280b732e470e8e391b52357c6f5803502b60a7c721872f05961c1c5c840479b5216f46af403180620224153805b05523452018cd8100ba01ac65c8d151c72091c70e80471c8a12c422e846708d23ac404d8d2b1ba6082460787e90fda3b1c3d281c3006236a46a08087058d011e68a82471c3a32e4023405d80ba0f941668063007a01140488e4480c7184c288832d0e3a030a02ece1d22d236042f5805d09e2018c3058e4480c7390c30986ff1a2a19dc7588dd30402062202ec5c30c1d016e7609169002608f4871405781b60774217404589ea3602020c28b063900de22e80358cfa173c29b84db055900ae6518c7f048e2efa007c04506650026007802b0012076c08c8035085e00fc09485c711a60a5402d90510236225413540358012076c015800f00ae330c27d8035004200dc0ac8095052a25cc27d8cc306da221c08d4037828e00ac2e984fb001200dc0ed80e90bd2179c0504037828e0b8401584fb0482174c01a83970fe609b201ac009078e00ac27d8cc300ae076c08c800f1dba03b401b8227006a01ec02e80411ce60e5c03082690ec20c9c0b5812f125a07445d9405d8012076c08c80ed005613ec01a800f02b223842f384b7004d00d600481191dba0f1c0068e590992016404e40098056003c004906d006a330c27d81191dba03b401b81a92132330c08c812520da184c06f8c3900e205aa01ac099007d0026015800f006a002401f8333023633ac15e826a801300d408c802b028e003c2e9805719864264031811d0c2600240d4803d02d233ac0b090b7023e1fcc3aa805c80c7085c0314035805600d466184fb08d2119c1b682390396093a01ac02b001e046c04b8035013308e416c4097801e0af4022c239002900d6675826a805700ac01a8169008a17b404b86130c1e0cec11c805e812f00d4015804508a6046403a8eb300b6025c0ed85ed078a0e3c0b28093044e238401080bb04da0b0c45e4045806a00ac0a382e10126089c02282950856046402d827704ce0d04443405b80b63962022c2bd04d6) (ReplayFast.packedGroup 6 0x418c800b14da00340ba839901a609642f781cb09623e8408688230d7100360a38003000200a42498a108017000c53f838306c61cc400080290232284408a80190ab203ac7cc87d30faa088472d87fd00d20cda004c059000200a40a38003153e18c44fb8007016a00f413883970602041407d8227152a00bc00480af025605b41b68a6d00162a5c18c807509620f3402e815280171cc40b7887b0309002605a803d028e000c54a8557000200a421e80dd06c618c4398816f08b6423c41c84b909761f3c54b817d00ea040c18f4007828e017a002c003000200a43e58a948007000c1cd8063000a000e08c8135050a28ec1428001000600a424488931caa001c3cf803d016a28e2003c285000628e417b8a288007046437f82830046000c1ba800586162542001c0e50dfe000401482830046122444f8817050a345c13e8003140e0e845134003945201e45124001800e000400183110179000e00080070736000c0048271033a0054002800e8013001c1cd80010012000c005800d0086184c0b28210801b004c30980108007000c005c059042e002c13740038472000a005c007000209c405e400380120f4c006800300150036003800107360032008c0590022054a004c0070002002405a80bc80130004003839b0012004c0bf8df3017a09c402d4013a036003c0b4861304e2001619d800480130164000800707360024008c04905610026003839b000206a40048be50332184a006c03b17c90026309802f000b03ec5f2400180b200040028009033a184c001801d0022100486385010ed60ce41a18345001a0adc84c8123137900460088013001a00440008009033a006c00140138012000480d80d901c5004600480050002023402c80050002426400e80090006007c00b8013018a0f5c06480990ed607a42338010803f0014000801d001206743098845032600040048239000500760008009000600143ae8fc5002600741f0806f15e5007600480011f8a067400180770037184c15b4003800610040408fc5061900260028001042e002418480b504e200540e5801f00420cec00d80fb003a179c855813d08820b3402c909919e20ab479782508043016410b800f00b600ac01b401f801200041388044803b1f7c036401b84e2005419d863d011601b2004c0010c2600040d48059042e0004002801b1be6340484c800900a6007c0b0826f001a059401e82cb10aa02cc3aa80a48037000400740098002184c00586130095001600080090c2600240008005057a0c3a004c0050002002413880150e59002602c8001000a002401e801b0352431c14e82b107260e5c02a401b807a406c0058161037a06ac12d81bf1575002602c821a800b0004002801b0042002405b800b0472435401840098002001400d867b0012439c005801c80430004002801b042e0c240ce800a80371c5430940058d9e00040108005021e184c03982f7016a03c407d803d0fbe1944003818d0002000c098801b0232030200dc0070ab21e743eb87d50f2a2124049801a80430004873840105d201041e9821e800b001400fc0010017011c0d4400580b2000410b830904de184c3ac87550fbe00141e981eb043e07bc005859d0012007610b83090172013c70f400b8c2605640b28064800b016417482b10111000602c81db06220c7400083c7000a002c00e8759075e0ffc4ce86fd097e01aa00ec001078e076c00e832f00d608cc31e8643097e130406280bf027a00b404a88e4803b016400e8eed0002014c030800704fa252404889f0803b01640ed8001078e0014012831d0eba015c0f682270fe612fc0b68c7502ca0692005c059078e0c7418881db00a6002c3aa801d003e0084012c5910b86219a010c0590d8a1fcc18d869c803f167476f8866803b0f1c0ed832f2066190c28a400b80b20e4c1e381db0fbe1dac5ab81eb0dee0ebc47085c3065d0016000831103b602da000c059000a001c1cd80010016085c13c877d00c2238c377800900a608d408c87bf015a027a002c0590002002c3ef801d040a07ac01e831100a6001c1cd811900c23b740da91130009007602c8001003e05dc18881db003a16742638ea508e603d4044401d80b2001c02980c706e600f400081770622085c004801d0a6e10ec4f68a31146628ec51c816f0aae02c200ec059018e00f400587df0622014c003839b004216440f5801d072e0e6400281b4803b0164005876b07fe0072010c1db027a23841e482c2803b076c1d788710325002e02c8001003e005c0bb8025063a0c440ed8053042e1d543ae800b003a00d401e9023004206f401380f901fe19cc01c8033035500e601c836d09ae252a013c0590002007c10b81db063a007401a902300a60c443ae817708e602241ff81ed175a3b7c42a80268043016400f902302ee076c010403580b209e40a28084804f016418e8755003e05dc18881db007a408c059802181fa11cc06b8088803b0164029831100020c743aa875d0016076c10286c301d20ffc2f8842f02b200744d6850b007a008442a8161016500860b09034803b01640bb8053042e118c068827901f203f407f803d0166090c7f38854801742ac7658bad0c9d000600380530622076c010800b0232007423d82051e3218ac28a90ab04c2018400080970079007602c831d00161d743aa802103b6)) (q (ReplayFast.packedGroup 3 0x2e001804d152e066c5368071062e28441c988a314fd00260818186800f001c0308008800f01640038271028e000c00080290226195c03f807b09322a5452c86e301ee2842004c147000627dc0008029153e18c40058a97001208dc5364009828e000c0048a59016a00f417b8001005200345088115020100360058003028e0bdc53f800914b20e0c4fb8a9f06c6000401486310e62001c05a827101a607d402c82590bde19441cc8175007a000c54b84bb14b20004014816f01ba2a544138fa10e0a10f42ab82570296188c144880b04ba257c1128dc8801701640a380030012296454f89f7000e02d401e827105ee) (q (ReplayFast.packedGroup 2 0x2e000802900062a740028a9f0e622a5421e80dd00c227dc647846b1126061c1dd816f000200a421e80030206010c54b84cf109a04642ad8a10800b000c0268a97000a019c01e40058016000c13f8a9513ee003403d80051485003600189f71422000c0268a97033629b400080290f96228c52182af14fd) (ReplayFast.packedGroup 1 0x28e001c0018a95001600f42ab800100522a740028a9f0e6210f406e806113ee05bc1b18c8f08d602c444983bb152e213425c80090651)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30025 : (runProg 6 (evenMask 217) (s30025,get4 s30025 0) p30025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R (R Z4763 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1817 u103 103),Z6154,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2647 56),(R Z7747 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z129 65),Z3850,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4839 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1976,(R (R Z6575 u44 44) u108 108),Z1976,Z1976⟩,(R u113 Z2933 113)⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨Z1414,Z5212,Z1414,Z1414⟩,⟨Z2230,(R Z6847 u64 64),Z2230,Z2230⟩,Z3054⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4439 u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),(R (R Z4782 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,(R (R Z6266 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1322,(R (R Z4859 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u56 Z2036 56),(R (R Z6629 u44 44) u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2972⟩,⟨⟨(R u76 Z499 76),Z4227,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1449 76),(R Z5318 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6958 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3091⟩,⟨⟨(R u80 Z806 80),(R Z4523 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),Z5714,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R (R Z4801 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R (R Z7830 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z290,(R (R Z4001 u8 8) u72 72),Z290,Z290⟩,⟨Z1350,(R (R Z4884 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z6666,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2992⟩,⟨⟨(R u76 Z539 76),(R Z4280 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3195⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨Z1735,(R (R Z6003 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R (R Z4819 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1954,Z6526,Z1954,Z1954⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z4025 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1386,(R Z5078 u84 84),Z1386,Z1386⟩,⟨Z2180,Z6807,Z2180,Z2180⟩,Z3029⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4361,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5401 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7307,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨Z957,Z4676,Z957,Z957⟩,⟨Z1762,Z6082,Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R (R Z7712 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z999,(R (R Z4769 u8 8) u72 72),Z999,Z999⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨Z2668,(R (R Z7752 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3857,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1254,(R (R Z4843 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1989,Z6590,Z1989,Z1989⟩,Z2946⟩,⟨⟨Z476,Z4168,Z476,Z476⟩,⟨Z1420,Z5219,Z1420,Z1420⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z714,Z4452,Z714,Z714⟩,⟨(R u93 Z1580 93),Z5588,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z7496,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6350,Z1857,Z1857⟩,⟨(R Z2731 u125 125),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3983 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1329,Z1329⟩,⟨(R u56 Z2047 56),(R (R Z6634 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2978⟩,⟨⟨Z503,Z4247,Z503,Z503⟩,⟨(R u76 Z1458 76),(R Z5327 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2317 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4531,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1659,Z5879,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R Z7847 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4006 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,(R (R Z4891 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2133,(R Z6698 u64 64),Z2133,Z2133⟩,Z2996⟩,⟨⟨(R u76 Z544 76),(R Z4303 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z7210,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3202⟩,⟨⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨Z1750,(R Z6026 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z7607,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R (R Z4824 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,(R (R Z6542 u44 44) u108 108),Z1963,Z1963⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4032 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1395,(R Z5086 u84 84),Z1395,Z1395⟩,⟨(R Z2185 u108 108),Z6812,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3033⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4381,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1529 93),Z5420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z7314,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z979,Z4724,Z979,Z979⟩,⟨Z1771,(R Z6098 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z4773 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1830,(R (R Z6207 u44 44) u108 108),Z1830,Z1830⟩,⟨(R Z2678 u84 84),(R (R Z7769 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3868,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,(R (R Z6602 u44 44) u108 108),Z1998,Z1998⟩,Z2959⟩,⟨⟨(R Z483 u12 12),(R Z4192 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1428,Z5262,Z1428,Z1428⟩,⟨(R Z2239 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4479,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5629 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z7516,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),(R (R Z6374 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2748 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z255,(R (R (R Z3988 u8 8) u72 72) u84 84),Z255,Z255⟩,⟨Z1337,(R (R Z4873 u8 8) u72 72),Z1337,Z1337⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6642 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2984⟩,⟨⟨Z512,(R Z4260 u84 84),Z512,Z512⟩,⟨(R u29 Z1473 29),(R Z5340 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z7091,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4543,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7560 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R (R Z4810 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1937,Z6442,Z1937,Z1937⟩,Z2787⟩,⟨⟨Z298,(R (R Z4013 u8 8) u72 72),Z298,Z298⟩,⟨Z1360,(R (R Z4901 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2146,(R (R Z6757 u44 44) u108 108),Z2146,Z2146⟩,Z3007⟩,⟨⟨(R u76 Z548 76),Z4320,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z931 u84 84),(R Z4643 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,Z6046,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z4829 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1967,Z6554,Z1967,Z1967⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R Z352 u103 103),(R (R Z4041 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,Z5146,Z1406,Z1406⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,(R u127 Z3038 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4388,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5446 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z7363 u44 44) u108 108),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z985 u84 84),(R (R Z4754 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z7722 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1007 24),(R (R Z4777 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1839 u44 44),Z6242,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2687 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3876,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,(R (R Z4853 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2030,Z6614,Z2030,Z2030⟩,Z2965⟩,⟨⟨Z495,Z4207,Z495,Z495⟩,⟨Z1440,(R Z5314 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R (R Z6910 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3083⟩,⟨⟨(R u80 Z755 80),Z4515,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5708,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2510 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z4796 u8 8) u72 72) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u108 108),Z6390,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2768,(R (R (R Z7822 u44 44) u64 64) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3992 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1344,Z1344⟩,⟨Z2083,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2083,Z2083⟩,Z2988⟩,⟨⟨Z531,(R Z4267 u84 84),Z531,Z531⟩,⟨(R u93 Z1484 93),(R Z5349 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z7138 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7581 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨(R u24 Z1155 24),(R (R Z4815 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1946 u46 46),Z6502,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u56 Z2797 56)⟩,⟨⟨Z315,(R (R (R Z4019 u8 8) u72 72) u103 103),Z315,Z315⟩,⟨Z1380,Z5071,Z1380,Z1380⟩,⟨(R (R Z2159 u44 44) u46 46),Z6800,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3023⟩,⟨⟨Z557,(R Z4338 u103 103),Z557,Z557⟩,⟨(R u29 Z1505 29),(R (R Z5390 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z7273 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u127 Z3244 127)⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨Z1758,Z6066,Z1758,Z1758⟩,⟨(R u49 Z2578 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1206 24),(R (R Z4833 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1972,(R Z6566 u64 64),Z1972,Z1972⟩,Z2916⟩,⟨⟨(R u65 Z441 65),(R Z4128 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5197 u84 84),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6834,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4427,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1552,Z5464,Z1552,Z1552⟩,⟨(R u80 Z2476 80),(R (R Z7378 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3302⟩,⟨⟨Z991,(R (R Z4758 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1812 u103 103),Z6138,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z996 24),(R (R Z4765 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨Z2648,(R (R Z7748 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z130 65),Z3852,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4840 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1983,Z6578,Z1983,Z1983⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨Z1415,Z5213,Z1415,Z1415⟩,⟨Z2231,Z6848,Z2231,Z2231⟩,Z3056⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4443,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5533,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z7490,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z6270,Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3950,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨(R u56 Z2038 56),(R (R Z6630 u44 44) u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2973⟩,⟨⟨(R u76 Z500 76),Z4231,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),(R Z5320 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3093⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4524 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z5715,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2515 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z4802 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6414,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z291,(R (R Z4002 u8 8) u72 72),Z291,Z291⟩,⟨Z1353,(R (R Z4886 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2993⟩,⟨⟨(R u76 Z541 76),(R Z4288 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),(R Z5357 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z7171 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3196⟩,⟨⟨Z906,Z4600,Z906,Z906⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R (R Z4820 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1956,(R Z6530 u64 64),Z1956,Z1956⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z323 u8 8),(R (R Z4027 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1390,(R Z5079 u84 84),Z1390,Z1390⟩,⟨Z2182,Z6808,Z2182,Z2182⟩,(R u127 Z3030 127)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4362,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5406 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z7309,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z959,Z4683,Z959,Z959⟩,⟨Z1763,Z6086,Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 Z1000 24),(R (R Z4770 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z6198,Z1824,Z1824⟩,⟨(R Z2675 u120 120),(R (R (R Z7753 u44 44) u64 64) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3860,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,Z6594,Z1990,Z1990⟩,Z2950⟩,⟨⟨Z477,Z4172,Z477,Z477⟩,⟨Z1422,Z5220,Z1422,Z1422⟩,⟨(R Z2236 u108 108),(R Z6862 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3074 u64 64)⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2498 49),Z7498,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6358,Z1860,Z1860⟩,⟨Z2734,Z7804,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3984 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R Z4869 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2067,(R (R Z6635 u44 44) u108 108),Z2067,Z2067⟩,Z2979⟩,⟨⟨Z504,(R Z4254 u84 84),Z504,Z504⟩,⟨(R Z1461 u84 84),(R Z5329 u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2318 109),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4532,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5899,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z7552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R (R Z4806 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,Z6430,Z1931,Z1931⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z295 u72 72),(R (R Z4007 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,(R (R Z4892 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2136,Z6702,Z2136,Z2136⟩,Z2997⟩,⟨⟨(R u76 Z545 76),Z4314,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),(R Z5366 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3205 u125 125)⟩,⟨⟨Z927,(R Z4627 u103 103),Z927,Z927⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z7611 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R (R Z4826 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,(R (R Z6543 u44 44) u108 108),Z1964,Z1964⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4037 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R Z5094 u103 103),Z1401,Z1401⟩,⟨(R Z2186 u108 108),Z6813,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3034⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4382,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1530 93),(R Z5423 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z7318,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z980,(R (R Z4751 u8 8) u72 72),Z980,Z980⟩,⟨Z1783,Z6102,Z1783,Z1783⟩,⟨(R u113 Z2604 113),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R (R Z4774 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1831,Z6210,Z1831,Z1831⟩,⟨(R (R Z2679 u84 84) u120 120),Z7770,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3873,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,(R (R Z6603 u44 44) u108 108),Z1999,Z1999⟩,Z2961⟩,⟨⟨(R u76 Z486 76),Z4194,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1431,Z5265,Z1431,Z1431⟩,⟨(R Z2240 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3079⟩,⟨⟨(R Z747 u16 16),Z4487,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5653,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2507 113),Z7517,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1091,Z1091⟩,⟨Z1867,Z6378,Z1867,Z1867⟩,⟨(R u56 Z2749 56),(R (R Z7819 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z256,(R (R Z3989 u8 8) u72 72),Z256,Z256⟩,⟨Z1341,(R (R Z4874 u8 8) u72 72),Z1341,Z1341⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6643 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2985⟩,⟨⟨Z524,(R Z4263 u84 84),Z524,Z524⟩,⟨(R u29 Z1475 29),(R Z5341 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R Z7106 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4544,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z7578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R Z6446 u64 64),Z1940,Z1940⟩,(R u56 Z2790 56)⟩,⟨⟨(R Z299 u72 72),(R (R Z4015 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨Z2156,(R (R Z6772 u44 44) u108 108),Z2156,Z2156⟩,Z3009⟩,⟨⟨Z551,Z4326,Z551,Z551⟩,⟨(R u29 Z1502 29),(R Z5379 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z932 u84 84),(R Z4644 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3801,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1202 24),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1968,Z6558,Z1968,Z1968⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u1 Z408 1),(R (R Z4043 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z5148,Z1407,Z1407⟩,⟨Z2204,Z6831,Z2204,Z2204⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5451,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,(R (R Z7370 u44 44) u108 108),Z2469,Z2469⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z986 u84 84),(R (R Z4755 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z6126,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z7726 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),(R (R Z4778 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1845,Z6254,Z1845,Z1845⟩,⟨Z2705,(R (R Z7779 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1307,(R (R Z4854 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2032,Z6618,Z2032,Z2032⟩,Z2967⟩,⟨⟨(R u76 Z496 76),Z4211,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1442 76),(R Z5315 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2304 45),(R (R Z6925 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3085⟩,⟨⟨(R u80 Z758 80),Z4519,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,(R Z5709 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7533,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,Z6394,Z1871,Z1871⟩,⟨Z2769,(R (R Z7823 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z281,(R (R Z3994 u8 8) u72 72),Z281,Z281⟩,⟨Z1347,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2989⟩,⟨⟨(R Z533 u12 12),(R Z4270 u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5350 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z7582,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u24 Z1158 24),(R (R Z4816 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1948 u46 46),(R (R Z6506 u44 44) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u127 Z2828 127)⟩,⟨⟨Z317,(R (R (R Z4020 u8 8) u72 72) u103 103),Z317,Z317⟩,⟨Z1381,(R Z5073 u84 84),Z1381,Z1381⟩,⟨Z2170,Z6801,Z2170,Z2170⟩,(R Z3025 u63 63)⟩,⟨⟨Z558,(R Z4340 u103 103),Z558,Z558⟩,⟨(R u29 Z1506 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z7274 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u127 Z3245 127)⟩,⟨⟨Z941,Z4663,Z941,Z941⟩,⟨Z1759,Z6070,Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4835 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1973,(R Z6567 u64 64),Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5206 u84 84),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z6838 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3045⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u80 Z2477 80),(R (R Z7379 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3303⟩,⟨⟨Z992,(R (R (R Z4760 u8 8) u72 72) u103 103),Z992,Z992⟩,⟨(R Z1813 u103 103),(R (R Z6142 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z7741 u44 44) u108 108),Z2628,Z2628⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,(R (R Z4766 u8 8) u72 72),Z997,Z997⟩,⟨Z1819,Z6182,Z1819,Z1819⟩,⟨Z2652,(R (R Z7749 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1984,Z6582,Z1984,Z1984⟩,(R u113 Z2939 113)⟩,⟨⟨Z465,(R Z4160 u103 103),Z465,Z465⟩,⟨Z1417,(R Z5214 u103 103),Z1417,Z1417⟩,⟨Z2232,(R (R Z6849 u44 44) u108 108),Z2232,Z2232⟩,Z3061⟩,⟨⟨(R u80 Z708 80),Z4447,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),Z5540,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1065,Z1065⟩,⟨Z1854,Z6278,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3979 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R (R Z4861 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u56 Z2042 56),(R (R Z6631 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2975⟩,⟨⟨(R u76 Z501 76),Z4236,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1452,(R Z5324 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2314 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3096⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4527,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5730 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2516 113),(R (R Z7548 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R (R Z4803 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6418,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R (R (R Z7832 u44 44) u64 64) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z292,(R (R Z4004 u8 8) u72 72),Z292,Z292⟩,⟨Z1354,(R (R Z4887 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6690,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2994⟩,⟨⟨(R u76 Z542 76),(R Z4292 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),(R Z5361 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3197⟩,⟨⟨Z907,Z4612,Z907,Z907⟩,⟨Z1737,Z6010,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R Z4821 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1957,Z6534,Z1957,Z1957⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z340,(R (R Z4028 u8 8) u72 72),Z340,Z340⟩,⟨Z1393,(R (R Z5080 u84 84) u103 103),Z1393,Z1393⟩,⟨(R Z2183 u108 108),Z6810,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4364,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5410 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7310,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z960,Z4687,Z960,Z960⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z7714 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1001 24),(R (R Z4771 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z6202,Z1825,Z1825⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7758 u64 64),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z164 u8 8),Z3861,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,(R Z6598 u64 64),Z1995,Z1995⟩,Z2953⟩,⟨⟨Z478,Z4180,Z478,Z478⟩,⟨Z1424,(R Z5260 u103 103),Z1424,Z1424⟩,⟨(R Z2237 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z722,Z4471,Z722,Z722⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5608,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2502 49),(R Z7500 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6362,Z1863,Z1863⟩,⟨(R u56 Z2736 56),(R Z7807 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z244,(R (R (R Z3986 u8 8) u72 72) u84 84),Z244,Z244⟩,⟨Z1332,(R (R Z4870 u8 8) u72 72),Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6638 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2982⟩,⟨⟨Z505,(R Z4256 u84 84),Z505,Z505⟩,⟨(R u29 Z1471 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z7082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4535,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5939,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z7553,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z4807 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1934,Z6434,Z1934,Z1934⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z296 u72 72),(R (R Z4008 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,(R (R Z4895 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2144,(R Z6706 u64 64),Z2144,Z2144⟩,Z2998⟩,⟨⟨(R u76 Z546 76),Z4316,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5370 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2381,(R (R Z7241 u44 44) u108 108),Z2381,Z2381⟩,(R Z3206 u125 125)⟩,⟨⟨Z929,(R Z4628 u103 103),Z929,Z929⟩,⟨Z1752,Z6034,Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R (R Z4827 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,Z6546,Z1965,Z1965⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4039 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z5138,Z1402,Z1402⟩,⟨Z2187,Z6815,Z2187,Z2187⟩,Z3035⟩,⟨⟨Z618,Z4383,Z618,Z618⟩,⟨(R u93 Z1531 93),(R Z5435 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7346 u44 44) u108 108),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨(R u113 Z2605 113),Z7718,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z4775 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1834,Z6218,Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7775 u64 64),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3874,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,Z6606,Z2001,Z2001⟩,Z2962⟩,⟨⟨(R u76 Z488 76),Z4196,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5266,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2241,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2241,Z2241⟩,Z3080⟩,⟨⟨(R Z748 u16 16),Z4491,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5669,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z7521 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z6382,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2750 56),(R (R Z7820 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z264,(R (R Z3990 u8 8) u72 72),Z264,Z264⟩,⟨Z1342,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6646 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2986⟩,⟨⟨Z525,(R Z4264 u84 84),Z525,Z525⟩,⟨(R u29 Z1476 29),(R Z5343 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z7579,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R Z4813 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1943,Z6494,Z1943,Z1943⟩,(R u56 Z2791 56)⟩,⟨⟨Z300,(R (R Z4016 u8 8) u72 72),Z300,Z300⟩,⟨Z1369,Z5066,Z1369,Z1369⟩,⟨(R (R Z2157 u44 44) u46 46),Z6795,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R Z3020 u63 63)⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨(R u29 Z1503 29),(R Z5380 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z7271 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z933 u84 84),Z4651,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨Z2575,(R Z7622 u64 64),Z2575,Z2575⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),(R (R Z4831 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1969,Z6562,Z1969,Z1969⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z4044 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1408,(R Z5193 u84 84),Z1408,Z1408⟩,⟨Z2209,(R (R Z6832 u44 44) u108 108),Z2209,Z2209⟩,(R u127 Z3042 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4391 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5454,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2470 80),(R Z7376 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u127 Z3297 127)⟩,⟨⟨Z988,(R (R Z4756 u8 8) u72 72),Z988,Z988⟩,⟨Z1801,Z6130,Z1801,Z1801⟩,⟨(R u113 Z2615 113),(R Z7731 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4779 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1847,Z6258,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R (R Z4856 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u56 Z2033 56),Z6622,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2968⟩,⟨⟨(R u76 Z497 76),(R Z4223 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1443,(R Z5316 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2305 45),Z6951,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3087⟩,⟨⟨Z776,Z4520,Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5710,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z7535,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1111 24),(R (R Z4799 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1873 45),(R Z6398 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,(R (R Z7824 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z282,(R (R Z3996 u8 8) u72 72),Z282,Z282⟩,⟨Z1348,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2990⟩,⟨⟨(R Z534 u12 12),(R Z4271 u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5352 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4595,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z6001 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z7583,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R (R Z4817 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1951,Z6510,Z1951,Z1951⟩,(R u127 Z2831 127)⟩,⟨⟨Z318,(R (R Z4023 u8 8) u72 72),Z318,Z318⟩,⟨Z1382,(R Z5074 u84 84),Z1382,Z1382⟩,⟨Z2171,Z6803,Z2171,Z2171⟩,(R u127 Z3026 127)⟩,⟨⟨Z564,Z4347,Z564,Z564⟩,⟨(R u29 Z1507 29),(R (R Z5395 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z7275 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u127 Z3246 127)⟩,⟨⟨Z953,Z4668,Z953,Z953⟩,⟨Z1760,(R (R Z6074 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z7706,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4836 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1974,Z6570,Z1974,Z1974⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨Z2215,Z6840,Z2215,Z2215⟩,Z3049⟩,⟨⟨(R Z692 u16 16),Z4435,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),(R (R Z7380 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3306⟩,⟨⟨Z993,(R (R Z4761 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1814 u103 103),Z6146,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2645 56),Z7742,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,(R (R (R Z4768 u8 8) u72 72) u84 84),Z998,Z998⟩,⟨Z1821,Z6190,Z1821,Z1821⟩,⟨Z2662,(R (R Z7750 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4842 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1987,Z6586,Z1987,Z1987⟩,(R Z2942 u125 125)⟩,⟨⟨Z466,Z4164,Z466,Z466⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨Z2233,(R (R Z6856 u44 44) u108 108),Z2233,Z2233⟩,Z3067⟩,⟨⟨(R u80 Z712 80),Z4448,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),(R Z5560 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z7495,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z6290 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1328,(R (R Z4866 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u56 Z2044 56),(R (R Z6633 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2976⟩,⟨⟨Z502,Z4243,Z502,Z502⟩,⟨(R u76 Z1455 76),(R Z5325 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4528,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1654 u88 88),Z5840,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z4804 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R (R Z6422 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),Z7833,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z293,(R (R Z4005 u8 8) u72 72),Z293,Z293⟩,⟨Z1355,(R (R Z4889 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z6694,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2995⟩,⟨⟨(R u76 Z543 76),(R Z4296 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R Z5363 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R (R Z7208 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3198⟩,⟨⟨Z908,(R Z4623 u103 103),Z908,Z908⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z7606,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R (R Z4823 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z6538,Z1962,Z1962⟩,(R u56 Z2846 56)⟩,⟨⟨Z343,(R (R Z4031 u8 8) u72 72),Z343,Z343⟩,⟨Z1394,(R Z5085 u84 84),Z1394,Z1394⟩,⟨(R Z2184 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3032 127)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4378,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5415 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R (R Z7313 u44 44) u108 108),Z2435,Z2435⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z962,Z4688,Z962,Z962⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1002 24),(R (R Z4772 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R (R Z6206 u44 44) u108 108),Z1828,Z1828⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7762 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z165 u12 12),Z3866,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,(R (R Z6601 u44 44) u108 108),Z1996,Z1996⟩,Z2958⟩,⟨⟨(R Z480 u12 12),Z4184,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1426,Z5261,Z1426,Z1426⟩,⟨(R Z2238 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5614,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨(R u93 Z1083 93),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z6366,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2737 56),(R Z7811 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z247,(R (R (R Z3987 u8 8) u72 72) u84 84),Z247,Z247⟩,⟨Z1335,(R (R Z4871 u8 8) u72 72),Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6639 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2983⟩,⟨⟨Z510,(R Z4258 u84 84),Z510,Z510⟩,⟨(R u29 Z1472 29),(R Z5333 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z7556 u64 64),Z2522,Z2522⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z6438,Z1936,Z1936⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z297 u72 72),(R (R Z4012 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1359,(R (R Z4896 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2145,(R Z6710 u64 64),Z2145,Z2145⟩,Z2999⟩,⟨⟨(R u76 Z547 76),Z4318,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,(R Z5373 u84 84),Z1500,Z1500⟩,⟨Z2382,(R (R Z7250 u44 44) u108 108),Z2382,Z2382⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z930 u84 84),(R Z4640 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,Z6038,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R (R Z4828 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1966,Z6550,Z1966,Z1966⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1404,(R Z5140 u103 103),Z1404,Z1404⟩,⟨(R Z2188 u108 108),(R Z6817 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5440,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7355 u44 44) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z984 u84 84),(R (R Z4753 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z7719,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z6238,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3875,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1299 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2002,Z6610,Z2002,Z2002⟩,Z2964⟩,⟨⟨(R u76 Z489 76),Z4203,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1439 u12 12),(R Z5313 u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2302 45),(R Z6873 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3082⟩,⟨⟨Z750,Z4496,Z750,Z750⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5691,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2509 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1105,Z1105⟩,⟨(R Z1869 u108 108),Z6386,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2754,(R (R Z7821 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z267,(R (R Z3991 u8 8) u72 72),Z267,Z267⟩,⟨Z1343,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1343,Z1343⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6647 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z2987⟩,⟨⟨Z529,(R Z4265 u84 84),Z529,Z529⟩,⟨(R u29 Z1483 29),(R Z5345 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7130 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4553,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z7580,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R (R Z4814 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1945 u46 46),Z6498,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u56 Z2793 56)⟩,⟨⟨Z314,(R (R (R Z4017 u8 8) u72 72) u103 103),Z314,Z314⟩,⟨Z1370,Z5070,Z1370,Z1370⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6799 u44 44) u108 108),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R Z3021 u63 63)⟩,⟨⟨Z556,Z4336,Z556,Z556⟩,⟨(R u29 Z1504 29),(R Z5388 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u127 Z3243 127)⟩,⟨⟨Z934,Z4652,Z934,Z934⟩,⟨Z1757,Z6062,Z1757,Z1757⟩,⟨(R u49 Z2577 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4832 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1971,(R Z6565 u64 64),Z1971,Z1971⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5196 u84 84),Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6833,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4392 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z5462,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2471 80),(R (R Z7377 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u24 Z990 24),(R (R Z4757 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1811,Z6134,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z7733,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4781 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1848,Z6262,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R (R Z4857 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2035,(R Z6626 u64 64),Z2035,Z2035⟩,Z2969⟩,⟨⟨(R u76 Z498 76),(R Z4224 u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1445 76),(R Z5317 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),Z6954,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3089⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4521 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u80 Z1642 80),Z5712,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2513 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z4800 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6406,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2777,(R (R (R Z7826 u44 44) u64 64) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z283,(R (R Z3998 u8 8) u72 72),Z283,Z283⟩,⟨Z1349,(R (R Z4883 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6658,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2991⟩,⟨⟨(R Z536 u12 12),(R Z4272 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5353 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z883,Z4596,Z883,Z883⟩,⟨Z1734,(R (R Z6002 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z7587 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1167,Z1167⟩,⟨Z1953,Z6518,Z1953,Z1953⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z320,(R (R Z4024 u8 8) u72 72),Z320,Z320⟩,⟨Z1383,(R Z5076 u84 84),Z1383,Z1383⟩,⟨Z2179,(R Z6805 u64 64),Z2179,Z2179⟩,Z3028⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4350,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5400 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨Z954,Z4675,Z954,Z954⟩,⟨Z1761,Z6078,Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z7708,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1212 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1975,(R (R Z6574 u44 44) u108 108),Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z5211,Z1413,Z1413⟩,⟨Z2229,(R (R Z6841 u44 44) u108 108),Z2229,Z2229⟩,Z3052⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4436,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5522,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),(R (R Z7381 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u24 Z994 24),(R (R Z4762 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨(R u56 Z2646 56),Z7745,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30025 ok30025)
