import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 8781505959783715651726) (lf 138546787123216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1130531059349127182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 110621361578709332567834670) (lf 1153052356020912142) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1188959098322862084) (lf 3506557) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 171528109367350) (lf 138550679928886) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798001593970114710) (lf 138005219508342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 1153012775078117412) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 1135001672419639340) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 140746615324680) (lf 1876131) (lf 1876131)) (node (lf 141303956185273) (lf 1107986675215024184) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637815433) (lf 1144030866671910996) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614661) (lf 131948912312384) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 1153051256375050252) (lf 16175145191) (lf 16175145191)) (node (lf 3514795) (lf 936856480538820676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 8929043885775664726162) (lf 138546787385360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 17181925396) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 936857579513495572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624254603) (lf 116553870237712) (lf 13624254603) (lf 13624254603)) (node (lf 516139) (lf 16644636744) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 138001863344196) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 9076689887159191650340) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1368227) (lf 100066497396790) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 136351119573038) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 1062963873080770640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8633859947400709554314) (lf 139646433230915) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 954875277631717452) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 7231862345302922264590) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 8781587036667273412678) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 1098979476296319140) (lf 139649520484396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327403610181) (lf 1130504672546062372) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 1108015258624950292) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 25839664226315) (lf 12214362166) (lf 25839664226315) (lf 25839664226315)) (node (lf 4362575925) (lf 14362083414) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 138002668650576) (lf 8389369941) (lf 8389369941)) (node (lf 69826975031351) (lf 1107982276497424422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 116561319460928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 1080962874132398132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 9076689871766028861448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358953199) (lf 140753998577782) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103915728511117) (lf 14227767312) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1135039055815114848) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 936845489046421518) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391789) (lf 1071971067906162768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3228021) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 112162266251316) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 137999850078246) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464107209818288) (lf 882787996242837526) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 1597536) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 783720899605282860) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1130534364192292972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323383) (lf 1153030367398641702) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11208532105) (lf 112156629106755) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 1135043457754038326) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1153003977374351372) (lf 16577847527) (lf 16577847527)) (node (lf 1157564759124410608) (lf 1153035866164822072) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11142328850567594852366) (lf 95663954444304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415751) (lf 1130533257969762312) (lf 14027415751) (lf 14027415751)) (node (lf 139104127590605) (lf 891790797451083790) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375425) (lf 140753058463832) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3490125) (lf 286727) (lf 286727)) (node (lf 132503030849709) (lf 1135017065582231568) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065127054) (lf 137999849668628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194347) (lf 891803990382395412) (lf 16175194347) (lf 16175194347))) (node (node (lf 1188989885118226438) (lf 3441023) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 136901614297269) (lf 14227767360) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 1130517868027969592) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781667380) (lf 1062946280089419812) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1515671) (lf 107214061436974) (lf 1515671) (lf 1515671)) (node (lf 1663171) (lf 819750796135940142) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933496) (lf 107763951403076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1044931881714614408) (lf 136353804476502) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 1117004871196311624) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803301) (lf 96766552866830) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260681) (lf 1153035866970128452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 64325255864357) (lf 95669054717996) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 1130504671606538262) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1098987168514752532) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 16643547152) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 117661435084876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 8707800041680603316260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078338053) (lf 954863182198366262) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 1116992775226048564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 141304224719069) (lf 140751448440912) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 6789149494732342476814) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1071965570348023878) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 137999715860516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 792724803948953622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 13422362691) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 139652339056726) (lf 8389107765) (lf 8389107765)) (node (lf 1810645) (lf 140754334384208) (lf 1810645) (lf 1810645)) (node (lf 140204444672243) (lf 1153022670817132582) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10847144907794593103878) (lf 139648916504640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 7822320307239519846454) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9002947931467330224136) (lf 7047274567) (lf 7047274567)) (node (lf 140204310388959) (lf 1153029269094957112) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 130303739076749) (lf 2031632) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 1071953477867782158) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 8707908152260916215888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3211639) (lf 10134560903) (lf 10134560903)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 8560181045397803286550) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243039678052057092) (lf 2031683) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114325175) (lf 810742497369554988) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401323098192) (lf 1130538762238869612) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968232630) (lf 8781587019075087368230) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637815463) (lf 1144026466477916236) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 1080973869248479296) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 140749300662284) (lf 16577781927) (lf 16577781927)) (node (lf 141304291852528) (lf 9076861034940148318264) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 97318524477583) (lf 136351521865744) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 140746615382024) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007368016167116) (lf 9076689875064563744782) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506497) (lf 9076870070726705397868) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1080976068271767568) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 138001997414420) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 11811880980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490004103) (lf 131952334995523) (lf 13490004103) (lf 13490004103)) (node (lf 1515701) (lf 2031680) (lf 1515701) (lf 1515701)) (node (lf 1549291054346960968) (lf 1130534360702631992) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905641320661) (lf 7305793448880598712356) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1548429) (lf 900818892459933748) (lf 1548429) (lf 1548429)) (node (lf 97926681115943860034904130) (lf 918829986595995694) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (node (lf 1040507) (lf 108863463030854) (lf 1040507) (lf 1040507))) (node (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1117010368754532424) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 6051207674188580175886) (lf 15638241481) (lf 15638241481)) (node (lf 3244301) (lf 1098986069003272260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 1044949469739221012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130517868967493702) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 1153035864822644772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773348927598900822020) (lf 107214598307894) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 7822320306140008218676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131196) (lf 134152230699096) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11068532865973856059404) (lf 1144052854756982908) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 1144026463994642508) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 747675609374965774) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309861) (lf 8781695123058330501190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 65424767508503) (lf 11677728814) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 1130537657895387172) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 891809493309505558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361882121) (lf 13691805772) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091061) (lf 17046683744) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 138005084799064) (lf 1826911) (lf 1826911)) (node (lf 140204444672215) (lf 1153029267886997542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15503581351) (lf 136352864952392) (lf 15503581351) (lf 15503581351)) (node (lf 15503777927) (lf 9298059833138968330294) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 1062924286098604040) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106302) (lf 8781541992974418231352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8707709976289488486540) (lf 94564442800144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 7674674275065304383502) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178809) (lf 9076861048134287851600) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 12214337590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 138001864065092) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 8560226081394077073430) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 94564442964012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 140754334629998) (lf 827427) (lf 827427)) (node (lf 141303956300021) (lf 1044926379995103270) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12416589989) (lf 116554675683395) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745221) (lf 112156629106752) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 891789697939456012) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195139) (lf 7674737355146901635140) (lf 3195139) (lf 3195139))) (node (node (lf 131403519221903) (lf 100062001020944) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 1130494775330652172) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 8781587005880947834894) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 116554675683344) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 138004547862548) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 891820483057057812) (lf 17114718443) (lf 17114718443))) (node (node (lf 1138699) (lf 94562496643088) (lf 1138699) (lf 1138699)) (node (lf 516157) (lf 116561655005256) (lf 516157) (lf 516157)) (node (lf 778315) (lf 140754334187576) (lf 778315) (lf 778315)) (node (lf 134706483601589) (lf 7674737337554715590692) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1335331) (lf 1080971125033140276) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 7527172397661583638574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1153012773199069192) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 1098987172541661254) (lf 2056427) (lf 2056427))) (node (node (lf 11611234443) (lf 131954482479200) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 9298239987019668127816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016073) (lf 7305586271203111387150) (lf 16712016073) (lf 16712016073)) (node (lf 3522833) (lf 9076861041537218084932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460773) (lf 11543511084) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 1130538756467507222) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 140751447654420) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13758472325) (lf 11677491246) (lf 13758472325) (lf 13758472325)) (node (lf 1466539) (lf 131955623329876) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040562678857908) (lf 828759099599945766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12148056197) (lf 136352529563702) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504451858498) (lf 9371846808334429126708) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 891787498916200456) (lf 15906676901) (lf 15906676901)) (node (lf 2089087) (lf 1108015262517346412) (lf 2089087) (lf 2089087))) (node (node (lf 95119232770189) (lf 12214255632) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1144030862041153620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 9002758783581515202574) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227943) (lf 9076870049835984470086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 139649654702126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184283844) (lf 1130504672680280102) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419117745) (lf 140749300744214) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1225023080250834952) (lf 14362001475) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564735) (lf 16913465468) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130534363923857512) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 8707755006783841157158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 9371909859828724056118) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 140746615881736) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002361) (lf 8560226100085774745656) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 61026049810471) (lf 95661806960656) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 74772696489992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 882783598196326414) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359035) (lf 1062977062656868440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 138004279984232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 140747555405846) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 810742501865848876) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011896) (lf 954857685445673004) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 1152998479547695112) (lf 1892581) (lf 1892581)) (node (lf 136905775456441) (lf 891813893100847160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637880997) (lf 136353670520916) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852041) (lf 1080980466318344256) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621357445551800392) (lf 1044912086343942156) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 131403384938639) (lf 116553870213136) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 1130493675953225742) (lf 16040845511) (lf 16040845511)) (node (lf 69826572574767) (lf 140747018534926) (lf 69826572574767) (lf 69826572574767)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 8781505959783715618958) (lf 918844280247222288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 1130533258372415502) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13503521126143666995246) (lf 936831191234035732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 171528109367348) (lf 139650191573046) (lf 171528109367348) (lf 171528109367348)) (node (lf 53332287348821) (lf 17181925552) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 891809494249029668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 95668450885678) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 1144008871808598060) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 6124994647185017716744) (lf 1925351) (lf 1925351)) (node (lf 1153058410315284712) (lf 140749837828152) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15637880969) (lf 117654187327555) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 138546787385408) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1153055654421626892) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 136355548889104) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1130493676490096662) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 108857557303316) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 10939531280) (lf 11476787339) (lf 11476787339)) (node (lf 516123) (lf 138551887888456) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 1153030367264423972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1400995) (lf 900819991971561526) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1144009971320225838) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 7305739390291907379208) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 1071971072335528016) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1417261) (lf 139651063988320) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1117009269511323724) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 7305649321597894688782) (lf 7449960523) (lf 7449960523)) (node (lf 3162391) (lf 9076734941847163109446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574692) (lf 98967723868206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48933972254741) (lf 1130511269615927332) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 140753863868436) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 25839664226311) (lf 1335360) (lf 25839664226311) (lf 25839664226311)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130531063778312272) (lf 8389369933) (lf 8389369933)) (node (lf 13798732086116386390102) (lf 140749300875302) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 13087014976) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1135006070466150452) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1153030365385375752) (lf 1892455) (lf 1892455)) (node (lf 141304358953183) (lf 7305793459875714990136) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 130304812916909) (lf 14362001424) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 1144046255204073568) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 96766553423886) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457325) (lf 1098992666073038928) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 116560312827956) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1130531060959739942) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445818464106941382832) (lf 1153029266813255702) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (node (lf 8523341879) (lf 1116988376642601004) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 1130537662727225452) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310192311) (lf 936839987864404006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637733541) (lf 112163273048140) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 9372080996614564446262) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047)) (node (lf 1157564759124410608) (lf 1044936275599753272) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 97318524510375) (lf 1135002771930857488) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730827) (lf 1130534357481406472) (lf 16040730827) (lf 16040730827)) (node (lf 139104127590573) (lf 8560181040999756775438) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408193) (lf 1108015258624950360) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3539277) (lf 548871) (lf 548871)) (node (lf 16174686383) (lf 1144024264971190288) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770662473870) (lf 16845766676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 936839987327189012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1188989885118226436) (lf 3539327) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1515703) (lf 14362001472) (lf 1515703) (lf 1515703)) (node (lf 1549291054346977364) (lf 138001058037816) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13724904574675183108148) (lf 140749300858916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12416376969) (lf 1135002774548742190) (lf 12416376969) (lf 12416376969)) (node (lf 1728707) (lf 1116992774823395374) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891)) (node (lf 1153058410315186360) (lf 1044942877501489220) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1044936279761125512) (lf 136353804738646) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 9298077857433082495048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 882783596853755918) (lf 16175145189) (lf 16175145189)) (node (lf 3293449) (lf 1044942872669519940) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 1130511268676403222) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 1107994367903711252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 138549404860432) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 13690994764) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 8781587017975575740452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773132750418740527108) (lf 954870335600754742) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 900818886352961588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 7674728314962298044424) (lf 6778560549) (lf 6778560549)) (node (lf 141304224653533) (lf 127555160834136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11068316684945203691532) (lf 1144046255204073539) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710789) (lf 1080976068271931468) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7231871352502177021966) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 1098987168514900038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930791) (lf 112161863598126) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1130531060825522212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 7305658333195195957270) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107757) (lf 16107044960) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 138004279394392) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538391) (lf 7305793449980110340134) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 7896107283534492270646) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9076734907762302648328) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 7674737348549831868472) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6936768500368374268044) (lf 16912449552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 140749300678670) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391797) (lf 8781695128555888640080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 135802505322663) (lf 16644472884) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1130538757541249062) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 8707754997987748134934) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132456466) (lf 2031811) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 17114325167) (lf 8855247897879028072492) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 140754334613612) (lf 843877) (lf 843877)) (node (lf 9150697582724241866934) (lf 9002947947960004640806) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416508041) (lf 1144026463994478659) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852101) (lf 136352864206912) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1153022669072302092) (lf 15503777959) (lf 15503777959)) (node (lf 141304157634800) (lf 1153051259327840312) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 131403519221927) (lf 1135006070465789968) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 140746616168456) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007368016167084) (lf 1153030365788028942) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 9076897092324469669996) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 136353132675088) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 138002668584980) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 17181310996) (lf 17114734831) (lf 17114734831))) (node (node (lf 1122437) (lf 1335312) (lf 1122437) (lf 1122437)) (node (lf 16711622837) (lf 16912449600) (lf 16711622837) (lf 16711622837)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 7674728330355460833316) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1810573) (lf 954862082686738484) (lf 1810573) (lf 1810573)) (node (lf 97926090784102505085681668) (lf 954858784151830574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 7231871349203642138632) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 1044943977013116998) (lf 2072827) (lf 2072827))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 9298122893429356281928) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803273) (lf 6124994650483552600078) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244303) (lf 1107993268392230980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025331) (lf 112161729380396) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1130533258909286422) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992464) (lf 1062963868517138452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988683) (lf 11543273516) (lf 11610988683) (lf 11610988683)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 138001997561926) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618382004) (lf 1044925280483475492) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12148121765) (lf 1080963977066709046) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9076680864566774104072) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345000124) (lf 135251742343256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11068532865973856010252) (lf 11543085072) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 1117024662674341964) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930661) (lf 8560036925811680657422) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 9076843028238220197958) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 131953073193006) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 1130538757407031332) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419314385) (lf 936845489583292438) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1224988445433233416) (lf 14228414548) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548461) (lf 16644964464) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 138005219033176) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672183) (lf 7674737338654227218470) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282290311) (lf 1135017068199903304) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 9371846809433940754486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1071931485487562760) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099733975230) (lf 9076689898154307928120) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8707709974640019669132) (lf 1080958476085461008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 1130511267736879112) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 828740402667782158) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211577) (lf 9076870055333542608976) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 138001998282822) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 8781587010278994346006) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984199) (lf 17046986878) (lf 47832446984199) (lf 47832446984199)) (node (lf 1441187619047702584) (lf 136350985093164) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1130538762775740532) (lf 942183) (lf 942183)) (node (lf 136905775554793) (lf 140748629147686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879620745) (lf 116561319559252) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 136353132675136) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800420) (lf 1153030365653811212) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3219847) (lf 891820484265033796) (lf 3219847) (lf 3219847))) (node (node (lf 96218744414351) (lf 136351656099856) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 1130531059214909452) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007367613317292) (lf 9076734911060837531662) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 1135023662652096528) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 138004682096660) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 936856480001851412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739467) (lf 100066497314832) (lf 1006739467) (lf 1006739467)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 891820483057057819) (lf 1007711) (lf 1007711)) (node (lf 139104933028069) (lf 891802892078989348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 303139) (lf 136351522775092) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7896125293534955274286) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 882802293115224072) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 140750777352262) (lf 2072701) (lf 2072701))) (node (node (lf 15772000427) (lf 16644595808) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 9372026963314640552008) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 7674521152677973508110) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 1153055658179723332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 846777897163571364) (lf 131952938975276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8929188018558074372242) (lf 140754333909014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 127550328864788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758734477) (lf 12080930868) (lf 13758734477) (lf 13758734477)) (node (lf 2056371) (lf 16644735060) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130537660177088582) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 891809494383247398) (lf 2023543) (lf 2023543))) (node (node (lf 15369412773) (lf 1135007172595253302) (lf 15369412773) (lf 15369412773)) (node (lf 12027664485213765386246) (lf 8855355988668131672116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529086) (lf 140753327489132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103915728511141) (lf 524304) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 9372026969911710318676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429613) (lf 9076545759876487626766) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260711) (lf 1153055658313941062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130511269750145062) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 7674674279463350894614) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 786467) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 17047683198) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1130537662458789992) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 8781541983078813581350) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1080963973644025910) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002353) (lf 8707800052675719594040) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 61027123585063) (lf 900815587817930768) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 74775045799944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 8560172033800502018062) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391803) (lf 1071984262045827160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 12214599734) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 138004548419692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415253) (lf 9076861016248450646038) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 9371909854331165917228) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 639585919782993928) (lf 1925349) (lf 1925349)) (node (lf 141303956283625) (lf 936849889374634040) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637717129) (lf 1135023667417153620) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 136353669611584) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551784008) (lf 1062926485121859596) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 7010555477762724118670) (lf 6442975248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 1130494775464869902) (lf 14966907023) (lf 14966907023)) (node (lf 69826438324271) (lf 1153049057485979662) (lf 69826438324271) (lf 69826438324271)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 8781505959233624260750) (lf 109957605818384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 140754333843470) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13503584176538450182190) (lf 891802890870751252) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 13422362688) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 1130511270958104632) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798484) (lf 936845490522816548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870385950048390) (lf 900815587817930787) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 7379517380278345973806) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 7305586267904576503816) (lf 1990887) (lf 1990887)) (node (lf 9445854497302812360888) (lf 891820490170613828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828759099600830600) (lf 117660831187030) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 138555109113920) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 675618010907705358) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 1135039055815114768) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 1130494776001740822) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 1044943972181000212) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 13087014928) (lf 13624270987) (lf 13624270987)) (node (lf 1007679) (lf 139651399532616) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1130533261996294212) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 936838888352776228) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 7379517383576880857140) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 828737104132898824) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 1098992670099800144) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 59926403964965) (lf 136355549306992) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 9298113888429124780108) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 7674584203072756809742) (lf 16040960235) (lf 16040960235)) (node (lf 3211543) (lf 1153035867104346182) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675520925860) (lf 100067235512366) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610133) (lf 1130512369127571492) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363505) (lf 7305649325995941199894) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961448974183116652550) (lf 548928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389140541) (lf 16644751446) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130533262801600592) (lf 14832804045) (lf 14832804045)) (node (lf 13798732086116386390070) (lf 7305739406784581795878) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10846928735012479320070) (lf 131952334995520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 1117024661063729204) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 936823495189987336) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953151) (lf 7674728341350577111096) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 130304007577741) (lf 786448) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 1044931880103510030) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506477) (lf 1107999865461997648) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818463007429755056) (lf 7674737329858134196246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 115460667523219) (lf 16107044931) (lf 115460667523219) (lf 115460667523219)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1108015258624950299) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363734) (lf 8560226090190170095654) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416589991) (lf 1080976071694614604) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745223) (lf 918844280247222336) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1153011673955860492) (lf 16040911015) (lf 16040911015)) (node (lf 141304291885304) (lf 140749837107256) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 97318524510351) (lf 98960341893136) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415695) (lf 1130537656016338952) (lf 14027415695) (lf 14027415695)) (node (lf 130307497500845) (lf 8707754993589701623822) (lf 130307497500845) (lf 130307497500845)) (node (lf 3440961) (lf 140753863868504) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 16174686381) (lf 954875276826345488) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 138001057775636) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 108863462883348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1122439) (lf 116561319460899) (lf 1122439) (lf 1122439)) (node (lf 16711622839) (lf 786496) (lf 16711622839) (lf 16711622839)) (node (lf 1549287205854937160) (lf 1130531062167699512) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724936101521842143284) (lf 7674674287159932289060) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1515657) (lf 1144009973803499566) (lf 1515657) (lf 1515657)) (node (lf 1613893) (lf 9371765740242601426990) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315)) (node (lf 1153058410180968632) (lf 140750643134532) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1044936280432230536) (lf 1135024766928781398) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035269) (lf 7896161336625625464904) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 891790796242714638) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 1062957271447437380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130512368188047382) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 140750776483860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887652990688889487364) (lf 139648916504592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548467) (lf 131955086458956) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 140754334285892) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 9002947946860493013028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10773348927599370608674) (lf 963877534855512118) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 98962489475124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 882780299661443080) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527037) (lf 129754184122456) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11068532865973856059428) (lf 139654621061246) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 42336231399437) (lf 136353132838988) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 7305658328797149446158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 1107994367903858758) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1130533259848810532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 7674593214670058078230) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9346855575561) (lf 13691543628) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 2031712) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 138004547862616) (lf 1810637) (lf 1810637)) (node (lf 136905775538359) (lf 7674728331454972461094) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282355879) (lf 963880284506996808) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 8855337975369133785142) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 1153035862943596552) (lf 7986864231) (lf 7986864231)) (node (lf 140203773386943) (lf 891813887195267128) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8707709976289488486564) (lf 17046683664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 1130494775062216712) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 7231952417295469838350) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359031) (lf 9003056057440805912656) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3277175) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 140754334040102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 8781541974282720559126) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 16912769148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139650796011694) (lf 9297969755648862617644) (lf 139650796011694) (lf 139650796011694)) (node (lf 942181) (lf 1130537662861443182) (lf 942181) (lf 942181)) (node (lf 9372063017957162926262) (lf 9076734924254977064998) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637880999) (lf 963886874261880899) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874309) (lf 1135017065582231616) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7305793435686459179020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 1153052358839484472) (lf 3162371) (lf 3162371))) (node (node (lf 105015240155279) (lf 1144013269854748688) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845521) (lf 140754333794312) (lf 16040845521) (lf 16040845521)) (node (lf 8855504637150434525356) (lf 936826793724870670) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 1153056760375722092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 7717953587) (lf 1135019264605519888) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192781) (lf 16845045780) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 936849882931986452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13490004101) (lf 548880) (lf 13490004101) (lf 13490004101)) (node (lf 16711622837) (lf 17046683712) (lf 16711622837) (lf 16711622837)) (node (lf 761931) (lf 1130538758749208632) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 882795692824231972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1810621) (lf 98962489499700) (lf 1810621) (lf 1810621)) (node (lf 97926681079912863791333380) (lf 136351119310894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 7305658325498614562824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 1062958375522631750) (lf 2089211) (lf 2089211))) (node (node (lf 7181017131) (lf 131952334995552) (lf 7181017131) (lf 7181017131)) (node (lf 8560226109437932765320) (lf 1144024264971386952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 792716007318929422) (lf 16712081641) (lf 16712081641)) (node (lf 3457297) (lf 140750642413636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573477) (lf 116559775957036) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171752) (lf 1071971067906097172) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472331) (lf 13087637548) (lf 13758472331) (lf 13758472331)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 1130531063107223622) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9150688575524852891828) (lf 140748494929956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11611185285) (lf 1080963973643788342) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 900818887963639860) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513899808129212) (lf 17181311064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318390292621) (lf 11677319184) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 1080980466318442580) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 8707610878401625505806) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 1153049061244076102) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 16644423726) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960574963908) (lf 140754334023716) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303419314353) (lf 96767090294806) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1225023080250851340) (lf 14227767363) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091053) (lf 138554572243056) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 17181925464) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440087) (lf 891803991590617126) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15503646887) (lf 1144024264971190339) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1117009268034928694) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1098953083654438920) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099197104318) (lf 1153030368606601272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1433647) (lf 1135001672419213328) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1130512367248523272) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 1153022669206519822) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277113) (lf 1153055658985029712) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 138002669371472) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 1153035863883120662) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047976952643590) (lf 17046683715) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 175926223028284) (lf 1117002670293975084) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 140754334679156) (lf 843843) (lf 843843)) (node (lf 136905775554745) (lf 9076861025044543668262) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637815461) (lf 1080980471888609364) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 1135019264605519936) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 936825694213242892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3285391) (lf 8560181070686570725444) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 109955995140112) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 1130533258238197772) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1044913185855569934) (lf 1957999) (lf 1957999)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 1144030862041055248) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 138005084798996) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 107758045659156) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 10939269136) (lf 9597722763) (lf 9597722763)) (node (lf 499739) (lf 13422559304) (lf 499739) (lf 499739)) (node (lf 778267) (lf 1130512371275055172) (lf 778267) (lf 778267)) (node (lf 139104933028053) (lf 8560181053094384680996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 319523) (lf 136351521988660) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 918829987938271278) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1062946278210371592) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 114361021169744) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745452171) (lf 138551552344160) (lf 11745452171) (lf 11745452171)) (node (lf 12175328511995280900106) (lf 1135043458961997896) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 8559964868217642598414) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 936857580050448454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 16644407340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1130494776941264932) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 129749620555796) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891447050372) (lf 12080144436) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056363) (lf 138552693194836) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260759) (lf 936845490657034278) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413499013) (lf 1135014320695902262) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 9298077846437966217268) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902398014) (lf 140753461706862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 97318390243469) (lf 13422362640) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1144050659156279382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 882802293517877262) (lf 59930162339885) (lf 59930162339885)) (node (lf 3309863) (lf 1044949469739286608) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730988573316399126) (lf 12080119860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 1130512369261789222) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014896) (lf 1153022669743390742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1543675923) (lf 1335392) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 139654889193596) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 1130538761970434152) (lf 2089183) (lf 2089183)) (node (lf 140204310421687) (lf 9002902911963730853926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707295297670) (lf 963882476215304227) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1135007169977778230) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153051256106614792) (lf 15638257863) (lf 15638257863)) (node (lf 141304358969585) (lf 8781587028970692018232) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 61026049777679) (lf 918829986595848208) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 137997836812296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 8781532962685419290638) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 1099005860212703320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 138004682637422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415221) (lf 7305658340891777351716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282159239) (lf 918841537910636588) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1080958476085887020) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1152999579059339272) (lf 1990885) (lf 1990885)) (node (lf 141303956283577) (lf 101166881636408) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416589961) (lf 1144030864524427348) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 1135023662652096576) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 140746884317196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 9076689904751377694788) (lf 3416479) (lf 3416479))) (node (node (lf 8781505959783715651750) (lf 131948912050192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 138000521609230) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 9076861011850404134926) (lf 69826438291503) (lf 69826438291503)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 11879702701) (lf 1080973869248479248) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065159822) (lf 137999715434516) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203907735787) (lf 936838887815544852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1188989884648439812) (lf 3383707) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416639157) (lf 13690830912) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1130512370469748792) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798452) (lf 96768029818916) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237129) (lf 95668451147822) (lf 1237129) (lf 1237129)) (node (lf 1630403) (lf 7896026214343152943150) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1153003977105915912) (lf 1892547) (lf 1892547)) (node (lf 1153058410315284664) (lf 936856486444400708) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1044936280432230564) (lf 1080981571400237142) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 8855355999663247949896) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 747675606019375118) (lf 15638257865) (lf 15638257865)) (node (lf 3211529) (lf 9002947964452679057476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 31339638464533) (lf 1144052852273938448) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 138000521674774) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 1071965570347876372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 909820592747806859) (lf 131952334995472) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 417835) (lf 116561923440716) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 8560226089090658467876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 918841538581725238) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7896026217641687826484) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719085) (lf 1107999869354557520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33538124849165) (lf 1135039058432458864) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 9371900864724097204300) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 792724803412082702) (lf 15906726091) (lf 15906726091)) (node (lf 3277079) (lf 1044943972181147718) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 11677466670) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1130517866685792292) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 7674584207470803320854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11745222795) (lf 1597504) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 138552827412566) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1130537660848177232) (lf 16980353237) (lf 16980353237)) (node (lf 13798700558169410289718) (lf 7674674288259443916838) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10847144912193109418018) (lf 138549404860480) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512007) (lf 9298239976024551850036) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 8560226073697495678984) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887615) (lf 882806687940509752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 130304812884133) (lf 16107044880) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 137997836255240) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824868412175078228012) (lf 1062946278613024782) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3522861) (lf 140751447720016) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597689991) (lf 3162487) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418983) (lf 12080382004) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 1130534359494672422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 891795195497594902) (lf 1990771) (lf 1990771))) (node (node (lf 1243022085866012676) (lf 2031779) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 1108015258960576620) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968363702) (lf 8707800042780114944038) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11879637129) (lf 1135019267223158860) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 109957605818432) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1153012773467504652) (lf 16577781959) (lf 16577781959)) (node (lf 141304291885296) (lf 1153049060304551992) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 105015240155303) (lf 98962489376784) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966988999) (lf 1130538755527983112) (lf 14966988999) (lf 14966988999)) (node (lf 139104127393965) (lf 8781541969884674048014) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473729) (lf 9076861061328427384936) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131953275027628) (lf 112156629106704) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 138001863180308) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 114361021104148) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490004103) (lf 117660831105059) (lf 13490004103) (lf 13490004103)) (node (lf 16711622839) (lf 16107044928) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977352) (lf 1130533261190987832) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104933028083) (lf 1153022670682914852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12349259912) (lf 819754099167117364) (lf 12349259912) (lf 12349259912)) (node (lf 46734412161093) (lf 900815587818078254) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 738665111585325064) (lf 1925283) (lf 1925283)) (node (lf 1024123) (lf 936857585956028486) (lf 1024123) (lf 1024123))) (node (node (lf 1044936280432214152) (lf 1144031964036055126) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912455598217) (lf 1117009269242888264) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 936826793187508238) (lf 16712016101) (lf 16712016101)) (node (lf 3195149) (lf 1071964470836396100) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337380) (lf 11543248940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 137998776336406) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 114355115524116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 139646432993296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548459) (lf 16644669516) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 936857579513495579) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 9076734923155465437220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10773348923200854310916) (lf 100066497658934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 136351521964084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131228) (lf 130853695766616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11068532857727317475340) (lf 139654621323390) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 1135019264605683788) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7674593210272011567118) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 140750776631366) (lf 3260709) (lf 3260709)))) (node (node (node (lf 882795696314450053) (lf 3244399) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130534359360454692) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347121) (lf 828759098526203926) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 44531361898505) (lf 13690830915) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548469) (lf 16912449632) (lf 1548469) (lf 1548469)) (node (lf 2072797) (lf 138004682096728) (lf 2072797) (lf 2072797)) (node (lf 140204444672231) (lf 882796792335859750) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745419399) (lf 1080973872671359048) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 1117002670965063734) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1044909887320686600) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106334) (lf 8560181064089500958776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8707655931444491223180) (lf 918828887084204048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 138000521560072) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 7305739393590442262542) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424567) (lf 1153049061915164752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 7010591510958326464662) (lf 139650057355316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 138001058758712) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 1153030366324899862) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039680132456452) (lf 16912449603) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1441187619047702584) (lf 1116992774689177644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 1130538762373087342) (lf 827459) (lf 827459)) (node (lf 9372058511608756486326) (lf 1153035864956862502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15637733513) (lf 963886881576763476) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 954875276826345536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 882782498684698636) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 1153055657374416952) (lf 3187075) (lf 3187075))) (node (node (lf 131404458762415) (lf 918834384642424848) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988943) (lf 137998104690700) (lf 14966988943) (lf 14966988943)) (node (lf 9298240007368015970476) (lf 8560226076996030562318) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 1144026463994478608) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 138004279394324) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 140749836845076) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646729) (lf 1597456) (lf 1646729) (lf 1646729)) (node (lf 2039993) (lf 112163608428616) (lf 2039993) (lf 2039993)) (node (lf 761883) (lf 140749836845083) (lf 761883) (lf 761883)) (node (lf 139104664576181) (lf 1153029267752779812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14765490316) (lf 107214464090164) (lf 14765490316) (lf 14765490316)) (node (lf 97926681115941660810297348) (lf 1135002771931004974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 747672310840082440) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 1071965574777389126) (lf 2056435) (lf 2056435))) (node (node (lf 11745468587) (lf 131948912312387) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1117024662405906504) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 6789077437138304417806) (lf 16175145161) (lf 16175145161)) (node (lf 3490065) (lf 1153049061109858372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 1098992666072973332) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11610988677) (lf 11678277678) (lf 11610988677) (lf 11610988677)) (node (lf 2056383) (lf 14227865684) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130533262130511942) (lf 1810525) (lf 1810525)) (node (lf 9298262528114529304756) (lf 9076861023945032040484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15369347237) (lf 1080971125167358006) (lf 15369347237) (lf 15369347237)) (node (lf 47833655336967) (lf 1117002670830846004) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 7674737322161552801800) (lf 15906676933) (lf 15906676933)) (node (lf 9335178535360133824700) (lf 1099008063262589036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130304007577771) (lf 12080021520) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 136353669709908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 8781397854696597929998) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 9076861042636729712710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 138550143057966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134155184283858) (lf 138000521805862) (lf 134155184283858) (lf 134155184283858)) (node (lf 132506789224625) (lf 1107982275423682582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1225023080250851336) (lf 14362632278) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2072765) (lf 139654083887216) (lf 2072765) (lf 2072765)) (node (lf 8523604055) (lf 1130533264412213352) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 8560181054193896308774) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15503515783) (lf 1144024269602144328) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1107960283043397640) (lf 6912794663) (lf 6912794663)) (node (lf 9408965512754617893054) (lf 936849883469054008) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 25841409253391) (lf 819750793317302288) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 7305793436785970806798) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309881) (lf 1153056758496673872) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 16845766744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 1044917583902081046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028280) (lf 918828888426643500) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 140754334695542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 1153055656166457382) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416491657) (lf 136353669611587) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 116554675683392) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 9076734909961325903884) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293443) (lf 8707755023276515573828) (lf 3293443) (lf 3293443))) (node (node (lf 105015105872015) (lf 112155286831120) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 137998238908430) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574827) (lf 1107963581578280974) (lf 69826572574827) (lf 69826572574827)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 131948912312336) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 138005219033108) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 140750642249748) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 112161125400592) (lf 11476770955) (lf 11476770955)) (node (lf 1007677) (lf 131954818023496) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1130517868833275972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 8781541981979301953572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1080959575597514798) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 140749300629512) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 1044949474571255888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15772016811) (lf 139648916504672) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 1144050658216755272) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 8781325797102559870990) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675520925874) (lf 138550008840236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 138000521789476) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363561) (lf 17180590100) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 1126004373065187498) (lf 139652204838996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 140754334302278) (lf 6241820749) (lf 6241820749)) (node (lf 69826975260727) (lf 96768164036646) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1117009267900710964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544365527102) (lf 140753864360052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 130304007577765) (lf 13690830864) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 136355548889184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 891809492772634638) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326247) (lf 1062963868517204048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130517866820010022) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 7305793441184017317910) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 786499) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 783720897457799212) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 140754334580840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323415) (lf 9076689888258703278118) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11879637157) (lf 963882483530252364) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 9372026953419035902006) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751857) (lf 9002947957855609290808) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11142328850567594852390) (lf 954858784151683088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 7674737325460087685134) (lf 132507057627309) (lf 132507057627309)) (node (lf 3350935) (lf 1108013059601662040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3473789) (lf 40133315338247) (lf 40133315338247)) (node (lf 171527639580724) (lf 16644489270) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568553853078) (lf 138005085290612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329300565) (lf 7674593222366639472676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429642887) (lf 136350985117740) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 136350985355308) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 74772696432648) (lf 1876163) (lf 1876163)) (node (lf 136905641238713) (lf 1062950678941237304) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637881009) (lf 1144030862041055299) (lf 15637881009) (lf 15637881009)) (node (lf 99135754527527676485877828) (lf 136353803845696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 9076861010750892507148) (lf 132506789404873) (lf 132506789404873)) (node (lf 3482023) (lf 1153030369411907652) (lf 3482023) (lf 3482023))) (node (node (lf 8781442908838841073806) (lf 16643522576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 1130511268139532302) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 1153051256509267982) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p33290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b92816c007000240b283dc8750f3941e60f48c7503ee07cc0288121060e15bc821c18f009a0fd41fd80c720da00b27d4c87310952ffe1f083e708da12d20f3c05301521ecc7d4856b00a201f408a830720f20d4a08ac3e707c207a4183838117fe410c06f80e1022a079a83cc3e707c2082c0f480a908da0d0c82c9077a0ca41d61e3842aa0d7147c11390698aee04c4818d07310753ea608480510ad60c1c029807d07d636f45fe838106a60f841f3846d096a0f1c2158dc7031e194c6e54dc78a7e01341964dc38f3a039a300c54d0016002428c862b0b3e15dc41c876f1062212c27b86bf0c011fce41187f28f67371c12380d100aa015c02c80510f66370c73290491c99370e068807f00ae01640288fa91e1e3b4c7ce812102ba15942af815f1f42370c7cf4fa981a201fc02b805300a241246d78ee31c16032c011810508b63a723d9cdc7048e01fc02a805700b201446f08fa91ca2392c090815d0aca157c0af8e6d1cd21ecc7224fa9848e371c6f0805500ae014c02890491b270fac6c94de180fe015c02c8051021241a48188de10196008c01283f1020a116c7128ed51d3a38227a7c4cf09693a762218007000241aa712c051000e00040ae855f02be3ea47d38f4f1c4a3a742218227205b03b4816848c9f530024000851d1c0a3a7c7d48e271ea2089c221848d0262205c839c8750f5538166e187b31d35370e6e187b3088638126f0c07f00ae016402980511b5a37846c6812102ba110c2b2855f1bce370c6f1503180fe015c0298051060e41241f583e91b62361c6db84431b8636cc32b8387206141c622d848ca0d3015c02c805300a241846df8ebb1c1a3c441f8812102ba110c78b855f1b863c4a830d04920570fac6d34dc7848e034403f805500ae01640298dc70f3e418c83483eb07d2364c6cf816902be36746c887b38a8a14740048001205615dc0558843025e1dee3bd87b28f3f371c068805700b21e7c838907320c23b4a839c0d100fe015c0298051000e000418390731b5e382c77181f108863ba46e18ee50aba0d4c22d906aa0e707ac0f48df11b1e37b422181691b8637ba838c30d01a2015c029807d00a20e4c1cd834302d236bc62f81ed03ca0fec1fa906f820a41b606f80e120830afc08ac11509691e7e6e3807f0152015c02c80530f3e41748308dad1c123b540f884431db6370c76b86570016001c000842b07524102830c07f00b2014c0f581e91bce36346f084431b8605a46f1505d861a01fc02b805300fa014418383e107d60fa482c8d871b6236dc2218dc31b66195c818c55d06a6116c818905b875210aa82cc3070242078c2b5835302be03ec02780a700591e7e3cf8dc6a08704840f180a702be013c016479f861a01fc054805700b201f400580070002410c1cb81691c123b5422180e90f3e1dd43f883170a564182821c07f00ae014c02883e107d60fa41f38343070e041406f80e120ca129c08a81e71b0e36c46d98db7205f110c6e141e783ce078c15f4dc781a2015402c805320b6034403f81091b8e371602b805900a6002c00380011b823c3c75e8e0f1df63c741fe84431e46370c78f81631b8a3a126e3c10900fe015c02c80530016001c00090591b1236fc75d8ef91c1a3c441f884431e2e370c78981631d063716295822720860c5a6e1c00b000241b26c4c07f00ae014c028830707d6369c6e18d890ad6110c1a9845b20620ea41da842b1b8e40bc3258dc4a0b301fc02c80531b92417482c4dc9801600041f583e9070e370c6c48dc51b92110c836c51d0a8a15dc8138316a0d7123440b88750f3a03a2834cd9903d2392a833c85110314176055905ca05f14740058001205e0c5a832c4b50562045a831cd9b03d2393282cc00b000e000470690591e2141861c3905f82ea39f282bc3eb20ad4176186805700b201f4004800700023aec70683971e22110c07481630f3e3a0c3ba852b0f5e04ba82dce531b2b39441f58d94a0b3110c820c0e920820c4a82bc3e904014156090815ca0a7142c3585051832e0802827c4c508a9413681b84e4a0971c5426e86250ea94126090856b02b9411e3f788750fa541162d781ac8f2321ac3c8502b8a8a40aa22cc4c908b1410e07690418fe240fe428879e909321ac424503d8cd61aba816d02d0f3940ee3898734a07321d43f74813910e204a3e0c87b0f8140de7fb8826a06b1d6c3ae8b84a0671fcc41187b087bf132c1ef503180160004189902f891a1fbc816c875102d1d4638a8750a057002c000851d062a40a62bb90278fde21d441d50258cda10ea274c4f709d22112811c5a50bd5216642c8636a043065c0fe501f8ac21b9a442c8790b6e1df442b863890b3221444388548eff1dfc42c501d8572081280dc123024a0afa80cc19703a1405e05f8204a02b1c4c16a85e70e6d096e16d825a8f2f401c17847818f021e5a809c133059a072a808c7e30f9721ec3e5500f86120c2c25a4ff99ff218e2806c5b70361402e10b9009832e0b3415f50079fee1f8a12dc21304b540163d4900390e61ed2800c0a901a91fae44582f10f071e0c3f54fff8ede20c427b47c9910e1f227fec43108ad3fee31b87231ff3215c7fbc87b10f13fd644388849fe70b340e64ff1907213a6439883085f30bd417bc885110e1f8214cc2f905320bda273c4e90926139a7f7c3a50801) (ReplayFast.packedGroup 6 0x370a333c6290a8a15e441f87750faa09fc2a286290af220ec3b987ab00120004333851f20fa04bc0d48e330c9e38e2333ce07188e08ac756853b1d62193c2d68ea900171454333800a9b1300240008d891d1a3d6428f85450aee20ec10787730346362a6c4cd891826311c83e8cc29b13002400082bf041e068c0e185ad1b1238c47538fc9044e149413f81311b2f41cc3e94d898a8a362428a8667001638cc83e8ea88017151400580090b3e18ac28c84f71fe215e26c4c0090002145c29d8577107620fc3b987750f561f54097827f1c0e08ac7564af5838e0454068807f00a6014482481e903d605a40af81651ba237c46f78da520fa363a0e3c1150ad604840e780d100fe014c6e08af51e0e362412f826d04d209947938efb18ea0c1c028810101f2383c1a983fd07f60e0c79187571e3e153483e8e850a7e013484180a3057e365c6ce86290cbe15e40e3883f02821dd411187d504fd36763b38f289b2f0b4416a81409b1304540688af51e0e014c6e0856b02420c1c0e7807f00fa014482481f303ee04247078efb1e3a36241c1816306a63a1422d8227169e40b42228f290df63c926c4c10918ea0c1c82148198eea20642464d85800e0004830827e95eb0454068807f0212371208ac56b00fe014c0288af507d6361408a904904be05a40af8d889b23068c1074d8b8f5604ba6c4c30700a204041a983e9070237746e68ddb1b4241f46c5411595ea15ac028820b1b0a0fac18380a900a601f41f083e7022a0d4c82c846d20ed361657a83eb0ad6048418380511b0a0d4c1f084271b1241240af8d909b2b14ac00580010886089c18b904704fd364618680a900fa014407c804f005a029c0cc820e9b1305343cf4d8595ea02a40288d85020241226c2c34320b91d5e38a875695eb15ac18381cf00fe014c03e805107d62ff457a8dbd07020d4c1f083e708da12d41e390751b8e0424080818f0b2a2d3a57ac05300fe15ac183805115ea37241a94af586863622425c8510fa91ece38586b8839f091c068807f00aa015c02c805300a2002400087b3039e212c7328d991cbe394472581e90242057427c85030a86157c0af8e691c8a147c2bb883b0ee61eac09781a303524204735484b848e015402b805300a2212c7298e4d20c64122425c07f00aa015c0298d930d7f015402c805307d60fa46ca8d9f02d2057c0b28d9d1b22365c57a82271b09073e12380d100fe015c02c805300a2073c35f8ddf1e1e3b4c0f4812102ba15942af815f02ca3e847cf8e991e9641f471046bf839e1ecc123805700b2014c0288dcf1d963aec6d68c5d060a1afc06583e507de042400980231c1204143b7c76f0cae0e3429890751bad1dbe22d805700b23b540298dad07de0f9462e807d0ede12d42188eed10630c14834476f80ae0164762830500fa0f1c3b78eed06611dbe03f805700b210f4228902d04563b7235fc05700b2073c6e78ebb00a636b40f281ed18ba091c02883e507de41bc0e7805700b2014c6e78dad0f663b2c75d80c707de0f940f88edb03aa0c1462e807f00a2002c0048001021203ec7048ec5210639f41138af51dae195c1c6853120ea12d423784311dbe0ca42a683c91db2167c0d48525025e1ea43b78831109613dc35f8604a1070c1408f804d0059375e19784310969373e0e787b3048e01fc02c805300a2002400081211b9e057427c85030a86157c83f8dd71b7e378c0af8da30a3e15dc41d87730f5604bc0d181a91bca42061e486510bd941fe090805102ba157c2b2856901960fbc08480130046041423b843120fe3de47828f751c323d0c0af907d1d2141fe28384f920d30cc4211832e9b9f073c02c805320d236fc0f58de700b2014c6c6c1091b1a373c03f805900a605a40af8de31b4641f61138af4a0d301640e781e918e61ecc78281f903ee07cc123807f00a20f941f780c7205641ba830c0ed20f61f4a815c1091df238341828f1718e6048402880fb005a0134741822715ea3c4c1c685310abe40ac25a84370862145419483c90b5940ae1c690750ca63c6a57ac0090002151428f9068839f1ecc12380d100fe015c029807d00a20c1c0e7904915ea3b346d78c5f01960fd41fd81090026008c7058ec71dc6041422d846d068612d46da832f0a623bb629f818a95eb091c824906107d636ac5fd83e707c20e041838247021218041a9855d15ea12d4070810495eb0f1c6e3818a8c0304241c08bfb060e11b425a83c720ea371c32b818a839f073c3d9824701a2015c029805115ea3af46d78c5f03da07941fa83fb20de015c0688053039e1ecc57a8daf00fe07547668e0b02123b1c7718ebd03e23ba41fd83f518be0c1c22d847508da0d0c77684b51b6a40ac77386011dca14c483cc4cd065140ae29b83d3065136ee29b83d3066136d621e8451205a08ac7754af583aa0c1c03f805700a6014481583eb1b560e041f083e907ce36dc57a83530ace15746dd8db30c0236d41e4865108552bd61c08bfb08da12d4105907483cf131425a41cf8f66034403f805300fa0024000810903ce073c6e08d8f1ba207ac0b4815f1be237bc6d2854520d5073e02881210ad60c1c05481e903e607e47838e0f1df63c7463a90791e3e0e0c298816306a63a141fa83fb08b611b411384b5205a10f422283291e4a0f4c79085ad039e06a428a8af50d26)) (q (ReplayFast.packedGroup 6 0x19b638b866c9b3b0bf428e836d062919b633684b49b37089c28f803d0261366628e83710aed365613f87b510e61f426c9c1970146032a6c7c6ab0e65125624a84e29b1b131418d83da9b171c5426d86e30ea5071e16e81c69b131a9c34a85149b0f0b2c2df872296930b1425e84d315eb139424ac2f5077f20ac41687e887770eec24a83be906312e424484de8f431c4c263869d0e6d1e7e26185b51ff51cd626587348f3b0e9438c84dd0c321d5415a85ac8ef31c4c39987350cd614d428a43c381420f0c05e47738e2a1b243a984a90ced1cb6272873f0d7f3fd4412460185d61d5a0e7c5310651002e28f812e8013034402a805900a6002c0e78e651b3200241f88e6c8013002c02a81cf00b2015c7258e5102d239a42a2800880ff0ba43a84009801601540e7805900ae392c72880531b3207a40b48e6901a2399403f80090002057c722851f0aee20ec3b987ab025e068c0d4820f0ca239aa0e7c00b01a201fc02a805700a6073c7298d9b1c9a05a40af81651c8e18041fe8e728caf1de43d046019ce2151428f8e5b001200042bb883b0ee61eac09882271c05073e005805500ae014c0e78d9284bf1bf43b4423980fa043a0e7c00b00fe1afa005c0d100fe015c02c805300a20024000800b039e377c7878ed303d204840b48f9f04723e842b2815d04be09b40af8f4b1f463a642a3851f0aee20ec3b987ab0262089c710423982d23e7c0848e211e9641f40af8e98839f002c02b805900a608e46d681cf07e23b6a0e7c00b00ae016411c8ebb039e01fc300865700ae01640298dad00a2032c7048ed50026015c02c879d0e5a417a3cec27b00ae01640298dad07de0f9462e807d1dae062c8178ecb0a7e20c421e8d8504563b743b7c44f08a212d2300c00b00ae016411c86010caf042476246018016015c02c8053047236b403f81cf1d76180406383ef07ca040407c8e091daa1dbc76b865720be016402b8c5d044e36546c28ecb087a1114182838d1dba41d457a476f80fe015c02c8051205e41f476590831cf91cb6013801300ae01646ca82271b123b2a300c00b00ae016411c81091d8a1804028805300b2015c00582391d7604246d68c5d01960f941f780130046009c6f081051c121dbc76546018016016411c805700a2014c75d8e091b5a031c1f783e503ca07b462e81cf000e00043cf8ecb20da420c6c58e7c8473002c02c805300a2048411c8dbf0e5a379c0f5856502d205746f1826d1bd2151c300472d8016016402982391b1a36fa300c05900a636fc0b48de300fe0024000815f1b46147c2bb883b0ee61eac09781a30352083c3288de48473002c03f805900a207cc11c860103d2032c1f883e507de008c084810504da09a4132879d19721cb23cec1690e5a321c6088cb520fa057c622472d8eae002400082bf208205a45a4815f0f3a3ee47d88e9f1c4e1cb47a8479d8f3a3ed47aa854d0e1600240008e051d46147c2bb883b0ee61eac09882230452089c7148e190a7619b422786b4969319645a4479d9ea638ac7d9907d02be3a82300c05900163c440848ef91c1a31cc11c805103e6073c03f83f107ca0fbc78b860104da09a413280f90eae0afc3ce80cb0026009c82080591df2361c0b18e831b2a089c7828d899b0a0e34298843d065d361e02c8ef900fa3c4c0c7902f1e0a14fc418843d089e36141158f188f3b0fc478b80c70f3a3c4c78d865316930b5c3b3479d80a240bc83e8f0521063a0a300c3ef07ca31cc02881f3020a008c06f80e1019607dc8204239801601fc02c823903d20fc422d812102120404712907e83e7028c0f980ca8473116c005807f00b204047068f111d3a3c1483f81f903e60f941f780c72055045636384ed0aed002e08a81cf01a201fc02b8053047218046d78ee302123b1c7058307015201443ce800b1dca15741a983831d9a36540ba8e7e8377087c15f400b87fa3ba4028907d205e39fc766800b0376032a005c3fd1dd240bc766907d1cfe14fc026811f07f60fd4183802301462d2400583451b8e0cbc26283dc969314fc026811f18be06fc0a082231b0a10f42228dbb1dd62bd681284b480173ba462f8ee70b5a002a0ddc53f009a047c62f805103da079406382072106050406f8223057e36140dd84451dd51e7677181091d8e382c62f830708b611cc23681011d3a3b341a183f5096a36d45a484451dd614ec83c4601822a014c02b83eb1b6204246c381cf00fe014430083870f391ece3528708870f0c1c1c3855d06a51e76029805707d236dc1f383e11b522fec183807d1b66062c8178dab0702013429f8dc710620f1c21e84b51b0a113c1158db88c030454029805707d636c46c3823900fe01f422d84731d3a36ac1f086008ccf085c1384239822a034402b80531b4e0fac75e41c7858a0bd20ddc53b009a06ec11c8140822b2bd4132826904da097c0e381150ad60c1c0e780d100fe014c03e80510012000408083530cce37446f98d8f02d2057c6f7872d1b49199e2b58121060e0144004800103d20fd41fe80cb02d2057c051839b0cce3f4c7558e351eba3f2c396c54720d5199e00480070002362431486671c2a3a346448f590a3e0afc2a2857910761dcc3ce87ab026204bc111822d03523d7c0748f5b0a7610f4327872d0f65199e00380010cce38c47538d8b844e09fc3e987758ee6) (ReplayFast.packedGroup 6 0x12320b6cea702da0f127a9c2cf057d1e9e33586e482db01a4084816d1cfe01447238d0d1d32155c17f8ea508be0cfc83f87f682db05b4034ce991ea601ac73f85571d1a01a4723824d05fe01443d34edf88be3b7a31dc52d0b4a18ec2f64f539a1a3a64028810f00ea3d4c73f509780663c5a76fc2ff1dbd4256168823a9dbf155c76f9093849a3d6a1e2cea7078a424682e8d0ca11f01842aa8e50a10f1c9c758504b9bb619a4363904b0f7d421636c8274a0bb06047424fb380ca42123d3cea508be0cfc3fd88510f4e3eca82cc6d908f93fc6182832e9dbf3a8419f47a3895e12ac23b44f190e61e8a1e2cea71fa63a347f890871dbe157418383c509e213ac76c8e7f00ae021c3c588230f7a376c0a58eaf1f921bcc1a98ead0706149c7494ff1a0ba0f14843908f1c8e3fc47578edf010e1e2c41187bd1bb641627f8cedf0aba0c1c27884eb08ea0d4c1c18e930a4e3ab433586eb048e09b473f80571fe1423e1e28edf00aa021c3c588230f7a4164846c4f109d6422e126814a89eb0c1402584f4a113075430150879d323b7c02c83c509d63c62842cf511d42376a83fc8730f0a41e27d8c4450d153b6e1cf8406878b0f1476d8fb09bb704746ed4edb9d0a0f142cc858502d239fc08e805720fe3a6418383531f923b7c04387870f1a1e2c43a87df10461fbc40d87bd0296155475786f31d4a3b6c7564fc9849e09347e48eaea0ff3a140b48e7f00ae0f147a58eaf20fe1efc3ef87ff20c63a922e2c59f0b8903de06e80f6878b417476c8e7f078a3abc76f8e851cca41fe2aa811d0296093c0bf8e8c9fe339940a54f5f887211ea77dc2ff04aa3a7c7ad8ea19df61ff2374c057010d13d61eb832c878b3b6473f907f1d320f1427a8e84878b0c1c2ad8c47005e00dc7508e930a620e0c1a9832d08d611c41ea83c5096913d67f88ea500ae021c3c3878b10ea208c3f787bd0fae3d7c02b811d0ab6052c13f84f50aa2088c75586e90c823a4c812c5312049420623584b4a0ff3b6473f80571ea73d4c02b9078a0fb136425a50799dbe021a83bc0571e2f374478b87f6a0e3153c301506f8a9e0cf2836c8750fde3b72835c1e5036e028c0d050698d921452831c0591ea14186123815ca0bf19bc15f426b89ba1d5a133c26704d60afa82ec05720b33b6473f504b8fbe21ba823c875106613da433c87310cd3ec67d88e8ca08719547584fa3800603da76dc55d1f460e0c74982fd006e3b6a7d1c30706a63e8c838502f8df63ac2815c11d00ae376e2aa8dda811716942f640898112000404550258706166a7fdc2fd006e0c5a7f8ce8d1fa705fc7424fcb8aaa3d2c7574f5f848e09347af8fc988ea391a7dcc11d0aba052c2a88eab0c7e1d042cd83430dc93ece07b80dd1c0d3ec63808eb09f4711147034fa1833e0afa7afc55d060e0d4c37583830cd63a4c7ae8eac9b7f36fc3f74f5d806e3b72374c037062e3b7421e8ead0a5e1ba27adc11d0aae052a6e1c11d049a370c0444f598ffa3bec0a44f538f1a1f7c3ff8dd09ea30bfc2a9845d067d3d2e37b8eb09e4f088c13f4f2586fa3a9275dcebb0f7d3c8e0438f1f8f1a1f7c42185769e3336bc0434f1790e61e1404341c1838206d415f4efb90461ef277cc1c507ae02f2776c5190aed3bae77285769dd315dc773c33d1dcb368c41c4edf8066381a76ec2fd0a4e3b6e22083169db305a47424daf8f1a1f7c3ff833c86770bfc19d447f860e0e146d7447d88fa12a423f4ed7886211ea769c66b0a761452766c443062d3b1e02a80f70006021a762c037010d3af612a8e6c9d771f7c42185729d4300d40188d629d3f154c232833e9d3b388402c8e839082021c73ec8230f1509de2b3806d06a509d613a82b304ed39ce0218de480b7016c04d800e9b37046c6cd4e718d5e086c2f94e6d823a396a735c11d049e052c6de85788f271ee443587929cd304740a48e659b82021a72dc54b00c2052a729c66b0dea1baa728c11d01ba09340a580f71c9b1eec722c8510f4d091609c8241848a0ab41204e3589b20d0c23b4e3389ba184c3a74e2b85d6412a714c2c505820b0c57646b98da601fa359c39f080517ce35c84fd0d6517be2f984fb0bdd389e38784c30156361c2df81b11c4b21fc3e1c85b0f8502962048401014a032a3e3c7ed0f8d38862a485769c2b064c0f04e0d8a7e0502705c5a50c4d382633586b09c0b0b9c1374e038a6e0f5c2f94df18f320eec3f6880a9bdf3f047de862b1f7d37a63ef8842825f046c01c81a9025d379e04e80ca9bcb027405e46ed8e2a1c4c3b246e98cd61ad2282c6e90a0a1bb26f1c121111315a40ae47dd85521fb43ee487191121f3e43887ce9bc3132422b4ddf8dce1b9413684789bbb10cc33b485f90ea217a0ccc123033200b26dcc0591b71376e127814a9baf007c28a4dd18aae0cf617f833c9b9f0bfc032833e9b9b1ebc431c85110c5372610b82be9b8b04842b285149b87052c6e0d0030f091eae3d58dbf90ea1e1a6ded003107136e617f833d010a36de3fb88730f0936d61bd836117a921f664982271839203e224887d10e2203a6d9c70f1ff536be023832e9b5b145438b8671096921e616e82f08efb21e43be882709c536ae162871e9b5312f438e431585fa0c526d3c2ff0671368e43987f69b43046c097471f8e1e1c7a38ec70f0e39367e38782c90e3d))) (q (q (ReplayFast.packedGroup 6 0x207c24f439d90060e72154c7db0551003e3b6800e8eef1ddc0074ddd80be41ba6e8c0651eb509de18382769b8f0d9c8314dbd823e3832292c7171bb904be292812e9b771c547194da580ca374239ac7130e69362e1828dba839f0c140e741f380e207ca33bc7170ced068609181a08e9f1c543a747538e2a1d4a3aac7150ea9050608f814086570c141954331860a0cc22d6c7190b591cce38987328e631c4c398472f8e261cba1a9c30706a50886092822088770c2c21d47378e261cda196c30506590ca618283289b0b13747e44d638ace3b62686c2e91b15311e03c904890870c146e3481b899640523f7c3cb06590f4e15c82b504e10ce62a482ff1dd60ce20aec37102b901a63b4869d0ecd016e02d810700d1052e2a5811d07a6052a3dfc4a5080d01a662380688edf185c32f40698ede01a2197c62b0ae103de030811d01ee393472d40699c8e39fc030832f00d2152c74687bf06aa3a943f783071a1a016a3dfcea51c8e0cbc183805b00d23a346238e7f023a152c1268e5b0f7e1f7c40d88431b3215dc7498517070a11fc21e848d1a1b116c23082771d5d311e02d81671d0920362a383d31d7913d629b84f48fef0b9c80547d78fbe1efa3eac39f07b91e2e2b090908ee316947f7476f821a016a2d4c4db0c010cbe74c80691d4a0d94703854905fe016c2d48e4708be0cfc3fb8873102a123421e844508863ab4749853b060a011c04b832e8b53041c02d415d807e3664813815c89df376c1e9cdbd0aed0996772857484bf12bc240405b9a1a01a4792805a8387112408ac827013321ec406405b9a1a0f4c73f80571c0e343475281c3022a41fc1e98e7f00d2152c22d902f0f1a1f7c40d884310de42642bb85791d5a13b4314805b1c8e11d475786c30e72097c758405b9d0a343475281c320fe0f4c73f80690a960994749902f0f1a1f7c42185770af218a422d881b21323ab47768ea90ede358c08e878b10461ef40a481d509de1e1c43a877100660374007805b0132369403980ca87a716a408a415d85fa147476641158386116c7428d0d00d241fc1e9805100ae01540298e7f1c8e3694090856b08ea07a4757815d048e04543ef878d011200246f38d6287a73a3483f8ea51a1a01a40e1845b1d0a381c817878d0f161f7c411881b108621bc3de90991d5a043c23a847300ee3abc2a38ddb022a15dc77685791cfe091c2768ea90c5204842b5815d2142180475887270ecd070e0e1810907a51dbe8438e0287a7391c0e1876f1cfe3434752805520f201a42a5878d0f161f7c41188430f7a15dc75e851b1d5e0f4c756476f838616a60b28e8487a701a41e98e7f0a961e343c587df10461ffc3de8e6d048e394c2b38e9907ab0bfc7e943d38ad209847294265806e3a0c6cc41c39a1a070c73f805700d2152c83f8e8d1c0e40bc3c588230f7a376c75785670fad070e703810f20fe15ac03b81211d0a343479380531b4a07a40ae826504d2091c18383f507f601a47558eaf0a8e15bc1a9839b1d1a311c3b781c3107e210442888230faa1e2c13f8089045600247568d630a76418402583d50661070e0348c470aee3bb42bc851b1d5218a47588ead0b521c9c83082bf07a6070c2f7476f988e10f46c2822b0ede3ab2793cd0d20f201a47558eaf0a8e41fc08780770ad63a143c687df108621bc2bb8eed0af213b475486291e4e428609081eb0b4a057431382470e721b12793c0691d5e151c42185770a363ab42bc86291dda3aa4276886f1d621c9c7938766a0c319b425a80e108753c9e090873909ba1b1430090609c0707147014eab80d241fc087856b1a1a3a347428889213a07a47558da50a8a014c83c87d78f16208c3eb878d0fbe210c03485771dda145c28d8ea91d5a19ac75886f10e4e1bac79386b0a0ff343474c805920fe41e208ac54702290c5e17e8316a11704740a5506b823a152c84545a98b5241aa84fc2d1057d42760f588889eb3047483781dd1eb1426e2a48daea1231d043725081819a0212444c075024209b44444f27848e3c9a83fc78d0fbe1ffc0348549067941762a5811d02961efc3ef8115908621bc08a504b8a363882817c033010d4096063802c9fa7117c19f4ee78a923b9a6f4c78d1bd215d27e4c6250c0136fe6df808688e311c48404ea78f7e13dc3ef883680d33a9c7e980689e970fec25a4ed9860e01dc23a83529067180c27b884d10ea20ca728c0611ca1214e262845680d33a9c82e8ed91cfe3a344298d0d00ae01a403b8e471e963abc2aa8ea508c21fba7a5cea71e964092034cd0d1db239fc7468ea710a61574183806906aa0d4c22d8fc9205e3ab48218eaf08ea043a817cea7205e409676c8d0d1d4e214c0348ea506e63a4c81287b4a087015c2aa904aa04b410c0c2472d89aa1cb276cced91d4d3f2e115886a908f21d44234409873e12d2202c40509561022435c24f1b2a376a427c86b109d214e74c80691d4e3a941b390908fdf394470347d98c060f163df87df10a505b644387d9055101a675383c500d23f4c03c8e7f00da343403b8e4700a23a343f78fcb02d93ee62c785148fdf39fc7468e47049a3a140b685550aa23abc75586411d4a1ed47498037010e1e1c3c5887510461fbc3de8edd1d5a3ac4297866b1f711ed62ae902482db093408e814b20fe1ed2034c3c500d204340b65099888a) (ReplayFast.packedGroup 6 0x26004808899d3370c7e48d5b01c235fc0188086889f33a47cc8381089d33a673e88411fd203147f385451b31113e0628fe71fd239f44208dc30a8a14fc421804d078e0f047f88577018a3f9c674851b1fd6113c73d4f4b809a3fc2791c7851e33368c6f4cdc31fd203147f3854507d60cf47db408580621514068862f1bd2021273dc3e7096939b67e48dc11ab5370e7e48d5b018a37047f340e1818a3f9c7e48d5b01c237061be8fe299cb412409840e19e723f246ad80e100a637f404e80571dea014480540e1818a3f9c0708eb70a3e37047f485451f923c8c6ad40e19b823f246ad80e11bfa014c04380e11bfa370c79c40e1809233947db8307023e01cc04e802d01b639046e08fc91ab633a41f583f51e7206f46f284cd07b211cc6de80e1044639ec02a808701ce40fc3c44dc39f92356c02980c51fce3fa43c2900302be3bd40ee8f5a9b833f246738d5a9b730e043ee4ce59f92356c6728ce780663902132c54504c933960628fe71f92356c02c8fe90a8a3c62062c0c51e711fbe298838d0fbb012c3f7447387ea3d2a236c2292159076e29786fb0b35069e7e480811ab503167f48fc91ab6429c7e98d7f02d23bd42a881a703b637f404d80cd0189076e7e48d5b21323edc1f590a51fa1069e7f481691dea15447e48d5b1fa635fc01890a7034e3f440ed8dfd07d642aa228c52b0629076e2a88031019a37020d3cfe902d23bd42a8817f1ed205d475b8fc91ab63f4c6bf8031214e33946748ce701a242a48518db9010a370c6fe8fb70f0e1e1473d8073207241cc8018e0d1cda0524845847308da0fd47cc81d903b6092425a84b71c82089c0958131034e14a43ee8feb1106114439281cf09962822856c529026142ae78c8fb6a1530d547e48d5b1fa635fc01890a71fd203440428787207239b48548f989cdb14ac73650a987063edc2a78db9806203446dc43a1874216b2850d0a11f6d365e6cb827ea14f3f246ad805702d23bd2824d04901d93f4e7f481691dea15447e48d5b00ae05d475b8035214e3f4c0a481dd1bfa0fac7db90151e2d3a9675287849fa73f246ad80350f7a39f404383551fc60dcc7cc804b1fa540567e48d5b202a0d740258f98a14f3f246ad8fd1214a3fa40b48ef50aa23f246ad805702ea3adc01a817f1ed23f448518dfd013a429c04387852006424473d806f019536466c8812aa14f3f246ad81d51b1d42961bc8fe2a147154402b80cf1b8307740428dc1029142861f58dfca1333f246ad83671fc540567e48d5b06aa0d8c1ae90148ae315c418a5093807e089c098509180c20934845508d80820d6c09890311c41421e250847aa0ff03ec072507d886241f283cc4c50fa941be020852b20c6089c835c7f50ef604c2831c443062d418675287a89f933f2479c50159fa23e647e9c5310fdd3f267e4901490330f5422f87fb90321fea7e4cfd31c8206040be81731fce3da475b854b1b3640c47e4504b82623ada7e9d04b1fa23f4c6fe805d1c823f8c0c08fe706ca152c7db817d02e63da475b8d9b0f52400c0a481dd07d23fa2825cfe306ee06047f3504389b211da7f6c6451fd93f4e720817d1ed206047f38fe302e63adc8218d9b20e620ec7e4837706ca3f4c7e85049a07e1eba821c54b202b059c77a500d849a3a7a805c1e901953f4e1f58fb69f97366c7204fc982e63adc28f85769eb7152c0a44f5980ae40ba189c03f06253abe2ef865e83f307e42b290549b4f3abc6d343d580c60f52793c68f0a293c96271876d104d3bee10b823a8a4b087c2924eeb833e1452774c4a9095e101a76fc5490a3a3ba276cc0f9005915c681385709da71bdc7454d9d875e3672189c44306253b361cf83d89d630ba415f4eafa0ce1fea756cf5108ba1fec833848e9d570184835480d8a3a2032754cea90af5099619e862f04c91e2e33586f10f153aa641c8ea59b46369274fc51d02953a7628d85769d33011c298832c9d27093472d47a78ab61bcc3d34e8d88aa12bc1ed457b8af613ac2bc4e858a6e1f52741c06d1c190e8e1d180a69cff311425a47778eee1ef2736c3b1062939ae1d384069cd314742ba4e5b9b4a394e7508dd09c9b14dc196479380ba380a062c1dd018a1e4c0a44e478fae0522719ce331d360d5c74a4e3386d60d7c7484e078942381a713c56b06a538362ae83529c0f12942014ddf8ad2377a701c54b1cd5363e02b8e689b0f0da474e479f8e1e1e7a277c54b09dd221e2a78f5890f7015c435487580ca3b7a439c2cb1c4d21b6165900c8fdf0c143f7485b86ca412a428c24f208520de02b8fca906b0184846482d860a3b4a415c0651df5208e17f8e9e90430194849400b8236002a40fc70f1b0d1fb63898d8e8e4b1c3c392412d823604b2095c11b025504c608d813086230bf4188431385fa0c4a18cc2fd0631096e13e825a828b04740a2433f85fe0cfa0a4c11d0291051e08e81468e771c4439d473d8e221cf2390c70f0e410d0617f83408e471c3c391473f8e221cfa3ccc7ed0f312026416882a8fbf20b4404478d8fbe1e321cec82307391dde41187768ffb208c3fe480790b6201a400c85b10011e5642d87948edb21ec3b642a990f60aa2402c87b10091f6e44387da8f9b221c3e6481d90a221b23c7c8750f1d003e439800e89ef20dc27b4803906a13da24fc821093d1f6e40e849e8edb)) (q (ReplayFast.packedGroup 6 0xc5287ac3eb00b51f663ec8148a1e70c1c20547ed898e0b443f647fb88ba1fec7a850f1829a0a2c0c650ef8522043a876c297021d277e2e585d70a29276e4ef848913b543ae185830708f143a625e8fd0a1031d7c84047e58ebe0b5c26790d320761a3c870425785b6095c3e7c2f30f9e1f92873c6a508b143962188454a1c7067410050e18baa172428a50df8d2e1aa428a50dd873e0a6c1ec50db89ce03543ccc799105d0d262bf834907210a6e29d8ff1036702e408b41af83660a6c0d750d78416435a12fc4d904be102a76dc4251db5436626a8a94a1af05340ff50d582a609d2869c2d70e6543462679080a19f0b0c84c50cd8ade1c22865c53d028143260a7818484071b4426d875283ff080c15a81fea18f136407d847aa18b1d743688dbaa1871b446c250c181520f6a85fc14d04e919b6336843aa17b185485c50b18dc642c285dcb3704fa2d3a85cc2eb0ea942de17b873ca16b064c43950b388720392858c10104e542be2dc8b8aa15b0e9c05350ab815206aa854c4c30e45429e338843aa14b1b4c3a950a3877a126426f50a19ac6101284fc53d0a721cda84cc19303611c962df84c30e49420616b903a903f130c40f50638eba185435c504b86a21012824c69f0e65022e29a808aa067056470245cd8bb2173428a501585be1cf2805c4190c6d37f616486830e41216642c8637093237f442b4fed842e3fae099823a9fd317e439f4fe7842e08fa7f1d0070e413f4e3cb87209fa30bc47e5d0070e453f266c883b690e321c439e4fb78a760cb27cccff50e7d3da610e843501c93d6e7fb87209e9704cc7918f398e4e0732791c13304793c7e21884789deb0d3428a4eb780e200b2741c5f910b139ee046818e9cdb0d3c07f847c8f3f10643cf4e4b8bba40ea720c8811012137a42cc8590e7d37f640283bc9b8319b435a4db7857207326d7c6c10e7936463ef88809ab721fc40383bc9a0b05340fd4d039ab6341403280631a0534166ad8d1500c234126adc05500ae016472547f180ae0d9c2ab80871b6e0cfa248c4430922419c01f87f120c5339e1c58e828f1f11b41148d9681c3010423690331db902167e48d5b19ce021407083fd1f6e3f246ad83f11fa20d8c3c74d7f8aae0522674c6b50d5e085c84f478f9e7233a407081691dea1e3c0428fc91ab60ff478b8fb68f1f02140708fc90f1e356a674c0e1010a3f246ad8ce90f1f01643c74ce981c202143c78fc91ab6339c7e48d5b1fce0da42a48daf19d107e603881f899d33f240438d5a80130024043478f87fa3eda320c0371b7e3b720d3c54b1b3104ae019837320c503867208fc91ab639ec7b480e11dea00cc6fe80530c8213ac0d38fd1019e02043c3878520e6400c0a48f3903aa33a410781a30f1e04ac75b4ce99fda02123c7cfc91ab639040198dfd00a6033c04087870f1e068c0de8d7f013602b20d3c64109d639047e48d5b1cf63da40708ef5006637f40298f1f1e72069c0438d8f0f0e07543c79073041e068c0958f231d6d04ae113812a834f3ce47208f1f1f92356c73d8f69006637f47368fe7034e1e1c3c2817520e6400c75b8f4b044e07546c846419c823f246ad80331bfa014c6748fe70c823704043464181c23bd46748fe70c823f4479c8e411e3e3f246ad8e7b1ed200cc6fe80530f0e1e143c790732006366c7ad8eb703aa083c0d18f23837a35fc04d80cd015933a63208fd11e72390478f8fc91ab600cc6fe81a70f0e1e1483990031e4607547a541a79f92356c0298085034e021c0668d7f202a33a27a5c0e11dea3f246ad8dfd00a602140a4855719d13c7e04286471e7119067208fc91ab6038477a80331bfa014c04280cf010239f44208f1f0c523ce43208fe70a960dec2ba4f1f9e723f246ad90a51cf63da40708ef51f92356c72080331bfa014c06780810f0a400c3c390731e3e3f9c79181d5028a368c81c8da51f6e3f8c8318f99070627d40ba827d20953c8e10781750346368475b4f1f9f92356c720803301c23bd46fe8053019e020473e88410a960dec2bb4e7b9f92356c720803301c23bd46fe80531cf63f9c2a58f391fc60df47ac87870f0a39f4839900310823d6c0ea8f1f0aea18a410781710346002c75b4f1f8a3e05c475b4f198a7e3d2a73dc17f1e7119be33782209bd3212c13f40e181c23ce26eec53f009a0cc26e1c7e305e515e62d581a081c303840b48fe681c302146fe8fc91ab603842bc837b06d23f44674c3e91f6d15e67e48d5b00a6057c75b844f806a021a070c0e102be3ada070c78720e605947e58f68818b142c27d86b4810b02146ee8dfc810b03840628fe71fd2370c2278eb70a3e151404285750c5e3f447918ce881c33fa40628fe71b86113c75b80850a3e15142ba862f1fa23f246ad805300b24282042cdc301c235fc7e48d5b108239f40048fc91ab603846bf8dc3108239f42bc8dfd10723fa40628fe7089e3adc28f80851e323f426eec0c51fce113c75b851f1b8603846bf8fe90a8a3f246ad8f1f0af300c40299080889f3f8c73d87851b46370c0628fe71fd23f4c2bc862f1fa237a42278dfd1bba3eda2bcce7b1cfa21046e18fe9018a3f9c2a285789bd339ec3c28da3018a3f9c7f4862f1bd23f427e9ce7b1cfa21046e180c51fce3fa47e48d5b00b23edc2bd862f089e3f4273dcdc301c235fc7e48d5b19d2) (ReplayFast.packedGroup 6 0x408c5658f3b0b6e28e20f2c5990e1a1a4c385874b0e9207922f2c4dd0ea507962b082cd0e2a406c16286790c321454484900f038e12dc7f140d395a245949018ad114ce47cc2f282c51c5636143a186f10dee1b4c8f282f50fc61f9c7fb879503ca4754854813b15560c748d08423073e0e6c2d7840700fa1c8c05f80d3096e43020f2ce2b0d921b3c37b86f10e860bac38a9213242207948798eeaa42338ac37886f72426025c884824105d6047c09c815f040a032490852138d921b3c1758715012e44240c7818d1dd6047c09c814f04024846063802d241f08648bb4eeb85720abc77551f9829e02440c551d5858a2bf48fc8b5b236a0c7416d82f50fc63fdc8ea84c10e4616bc09d8540a1e70c24879520d85720abc11f4af98cf21a9457c51d1a3a23cea904c21b0ced2be638f87210b6e130457c52038c4a2b428fdc2db05e941ae7458f0d08a201048354995932a266428a4af78b6e2bda8fccbab236a2bf22f2c625240638ac3b591fb0ba617948fc51fba3f6065c8dd91f989ba108c6c2911b0d9e0bac38a91f8a407480c9048535027e0902904c625240638ac3b585a905d61c542f4850b0b4e13746c286f10da647942d782c52412402410c843b096a12dc905c723236746cc4415209859a132408b920783920902902c6a3048116a636885a8a38f1a8c8e35203840e3ada900c3a50b5947fe56590a915553ade0cb82cd1d6d47f610c802ca3f704fc2c686a3234147e616690092036086c28a51f7899a11ca8fac0a9022d472e37091ca8f031e043f451f38522299a8f8c4af080147be26683d8a3db159c37551eb8e2a180425a85670ce211ac37551e985d61c5437086dd1dd5479e025839a9dd7406c77582bea3cb0b6c53d51e396422bfc5d68193231d2c2616e8b08a3c32bfc8da8bac96130b6c584505185d641428efc21b057d451e8a38720a3bb132408b511b8612446a8edc04b066147663388514a3af13743a751d59756467c5da51d386360f628e8c5b715fd473e16691a9899a46a28e6c6210a29472e36e8514a31f16fc8c751c98eba38aa8e3c70d0e0e163483451c58da636128e1c2db0f2d36362118d8ca38302ec8dfc4230fa946e626691b8a37b0b4c05d81d0a377186c1d051b985a646a28dbc615041219728dac2c5103e21cc44182a123671e0c17a51b1833616b28c2c597230946be13d8298a35b0b34099820d235745641214ff98b6a10647fc90a8a35302ec08b50a98b6a42a28d3c0a90fa9469609d818ea347082c173814d0cbe09c4366860a9b6f08346db51a1863a15028cfc31b08b14676206876ea33706fc12051998a2a46440ad8270a32f16643865195886245ea8c3c6790d4a461c3905193824e06ba8c8c6cd0dae14528c7c0ab0361463603e80d8a3171f243f051898c12183c28a518789822ee28c2c20d2309198e2138662a30b025c8c1c133031d460626c8406a2ff0b34104813f22fb065c0e64611868611f2305c60b0c221452741c2e51d051cb6388872c81db00f4076426586c20992891c54b224543a616290e8a2030d9c880508d8a56423274fc3711d3d3b7e1ad8edea21b1a94886429b8a760a6a7f4c2e51fd145ee264915c9d0b0e7c742432f8a8a0cba8bcc51b220944de2949136a1630ba485850c78872431a87cc03321f145de167823e9e470b347914f5986fa3d6277cc04b1df10e76180839ca2e7081c8b94daf85c636ba8adc2d122b5455e26e915688a301042284d7f80ca35fa840c4cf210137f62608dfc9ebb0dcc7ae472585961c92411c063104544f629c913ca1a7133c8694e2780f2389a6dec04d1b7945d638982d70e6e17842e784b5086e14528b9c2eb0c420544810517189761054272510d842e44328b7c8830f06071a8b6c2d10d5608fa702c14d1c0936be26b8dae85370ca4266829aa2d713542714e859d0a0f6a04ec219013945a611d864922b1459e86191658ed638aa129cff50e7e1cec24e825302d9458e27191618d7e1cf2682c2e71a09457e25084a922bb1a9422b515b8d3e1cc28acc2b9055a3ade09981cc813b07f4100809d1d6d36de1668293026636dc79151578c3e1b3c3a75155881a03528a9c41901a945463688706a29f01c46f15143a286101a8a6c4cd022d452e2f38734a293186428a5147896e045a8a2c4250fa9450e6f38073080145062d78660a27f0bac30a8750a0d31b3c834513d809207240a0513b806e14746c34e99806a147c6c340ed888a08b4076432f8a320cba1c5cce709b20e2c298847f1d3213142188408a27313141cf907ca26f08b4098426580ca099289ac171047d44ce21186b2a26309340a5512f8d3a1cca896c3c90bd144ae0378104a253041c23d488780ca221a883c0410a5636826ebc0211bad0e361c69106a12714ac84951278a3a0c521c0c381220d44961c09124a09b413439151258792210a672c529045a3392891c5190ae944863e187e6a23f1b4423b487586ce21d288ec45f0fe1440e2ab8e50871f14dc023838f2205446e1838400a2330a3c88bc1010db209ca88ac7590e65444e1488184a2231a3c33b510f9ac6043a829d0530bd54436144823e801300c4004510b80b20cfa884c305060e0e5a883c537220544162a38576a2070f24196510180b2021a87fc5030be143f63bd84f6a1f711743f850f980aa020287bc3b506ea)))) (q (q (q (ReplayFast.packedGroup 6 0xbd43f18ff7054e1c8a129ca5104a62b840e387e30f823fdc167915515952b8612982c515c20b7c17a87e31fee0b348f94ae1859a094c57082c516462f0c0e387e31fee42a48d48bb084a72b841298fe3042e451c52882c505be0bd43f18ff70f82085c1679177047619e451c81270e42064c0d591e1896e47d28a3c2c516462c0c0e391b503261f8c5d887c1059e47827f1c253042e2b848bb8679059a46a41628fe305be0bd43f18ff7054e1c827f1c2c516462ec40e384c31fc53bae38c8eea96130c3c3ef83ba84a729445849147058a0bd43f087c91fea2b8438782cf242a02fc5688a7b147236bc8da819315822aac26c8252a42b2c2416282f50fc21f247fa8ad1147246d40c98aab03c21334212839f0bea045c8a18a7b09b236bc5605213899a2eb2129cedb0bea094c0ef47818f02035a8a3ca51058a071c3f18ff7228d433635d90cca3ab164c3845147859a0834590c13323a92b86590914724262b822f2c6d30bc9484e10b82e90e2a0b140e082f50fc61f047fb82cf22ee0afc33c81910e4212dc08b80a9159621b451c4ae19612451c59082c505ea1f8c3e08ff7059e2b2c854915515c22c742db84cd23c71c7c08b86790152464e8c98240a2ab0b1451c91ff0b6e478c86751478e2a455410b82e903820b3416282f50fc63fdc8bb82bf047619e40dc9146a3e746a48ff515596120b3416282f50fc63fdc15387211fdb19e458f4b218c262c825d0c13f24092c8659092031fda47cc0e0821722ee0b3c11d853d05d20b1438d84dd0eae1b7435782f509921f8c3f381171fee1e5405491551741484626e87549fdb3fb459052038eba1ae28f9c0bf09ba3b6c51c9185a36a2aaa590d1851641478611d84cd208b049c855811696432c2416282f5208a4784590504596120b1482282f4a3c702a48a6504594a22c843ae87e30f820b3c16284dd0eaa0acc8bb823b0d46047c09388e1147241a40c990450f392c8616782c50fc61f048f184dd084a0e7c2668b20a3c31d746dd51d58476474612091590cf216bc38f51c78d463c8a8e2c79d20d147060998186a35b19e48c5c4311bc1461658482c505ea1f8c7fb82cd054e1c8c39085af218319e48d642a7896e130c08b80bb1555076615381d904b140968e291649fd703248124bb5843240220dbceef1cea09347b040d3a3e6299c56880d3036e2ed426e84270c2646147f5861309ba109c88d85930eba196c6dd91570e1a430436486a5188e025c0c5839b023e277c6ee4feb859e3fac08b9143073e47828c2c0d314ce47cc8c250c1814a023c1cc506b9bce00446f24feb899a478275bc6af0992403a5dfc2cd037208ea5dbc2cd0bb204fc0e94bb5858a0704213861305ea1f8c7fb8ba185d2137488d8757042e1c541679177203608ec33c853d0e42472c25b83a51643450c08b426b8d5e08fa0dbc0d323e6299c56881b704d618548c2842715fe46d45d6874789ba0e7c26691eb080119fe1048eb684d706dc56891f314ce079426e8d8515fe46d413544fb898a474a135c6dd042e1c541679177047614f48f486af0e8e258a0f2c21705d61c5480441b781a6472456840d3858a47cc5338ad101a607943b581b70382137417a87550fc60acc1558ff7177e09ac7f5820e84d70b148bb823b0cf21c7c2d7813323a1070616e8a50836f1dac162826b176a2c2417a87e31fee2efc85481b7041e41aa0dbc7150e961d242b08bbf058a2c2417a87e31fee0b3480d84fb0cfe070415f8f23033606dc3358ba08cff04cc1628b0905ea1f8c7fb824105720b3433c871f0b5e074c05d91fe89f70b3480d82c516120bd43f18ff709f60afc0cd8b210cd645da27dc1a3058a42a42b0835504361bac22d8f3509f63cfc5d6848f233e205c5db9073026619fc0968e8a89f7086c15c82cd0ac213ec11a85a503993d4e33c919e976b09ac3a4874b0ed61c5436e8bbf176a083c86088830f06071c57091b50b6e3d4c79d50c1858a42a4835d1d11ea70d542f790230a2e14e418e906a976b085c2b082c5059a406c15f819b164207040db8f231742220c3c181c714a12e8633c90a90e4212dc260900f237e14543568ba09643158416283551e4613ec4418783038e2c8227dd0a90cf220b438f87210b6612dc8078515027e41aa135c76b09ba1d4c1598bbf15f2083c8e890230a6a45da0f2c0d323e6299c56881e509f609ac37b8bb5041e025c0c68889021d2ed613586f1163f04cc1204747898a403a135c2c5159609ac58482f50fc63fdc26e875705662be4155874695f30b347f5426b85d209aa27dc2c50d722c2417a87e31fee13743aa874f05660aac56584fb0e8f2be411f44fb959613ec379917689f7430438641e581a647cc5338ad103ca1d0427d85ab8b1a1a8c38444fb95a2299c8f980d303ca1d1c3a08715176a16ac27d8599058a2c2417a87e31fee2be438444fb858a2c2427d82f48b5717d410b8271028604842b28599163e1c24162869315f2220c3c181c7121214542d58f52963f2bf458f82dd0326071c8c581de976b1d047f68599058a2ed458482f50fc63fdc8608708a34313348df50c1a15219e4352871f0e4216bc25b84c123822e827f6c2cd1fd93bae0cd82be976b0b1458f81c709f71f8c7fb84fb0b321c2227dc6790d4a1c842608bb483cb079427f850109f6471a0f2c1e5041e) (ReplayFast.packedGroup 6 0x90a8e6c61b23994b16205834308554b0e16181b0a583057c10252bf9bda35d40668d448037006c00880bca57b0b4435584c70e6d15fe21383958afe0d141ca47478c4a1d1a95dc4d9201d4ae630b8eda975716fc5d552b7883202ac06c43a3833a02d41d152b5834a1c7a959c5330a5e0902958c3d10bdd4abe28585030dd54ab621892ab8636413a954c7671e054a9e29a85eaa54b15a437552a3833a42b2950c123024207f20ffcfeb03fd4a7e1d2907ca53b0b3c8ef81fd2537054428a51998a7217aa871c2170d461a4c8cc4fa18e323e82311c61d0c4614520ffc1ff21c6056401651df8e2e477a94cc04904814456168869f222915e60518578a52f1a7c3ac90d2a52b133416781b28cc7165c3315293887212d2948c2cf16414a3e17b928d85860bd242cc0ab0b7212fc42c528b823e049411e51538156454a77ac407080a0e9477a5289a01e13344b152878d4a45da852c2e9214937c611d853d047d104e05585bf08260c3c6f880d8a50b1374309839f084a450a934c39f084a101c3049268835f02ac2df81aea507061c0c7806b20a94a0626585db0e6d49c69388722a0f3109483c42e185be0bd20ecc2e11fea1f340ec816ca4ff064c0d5527d8da609ca93dc5930e1949e609c8043031549de2ca865aa4eb0ebc2285273898a0f62938c4930e7d49be3518693231149b62b386e6a3e3109c8f8526b8a6a14bc32d5269884a101c307851513be14ec1ec526789421152932c6d70e15498e21c8478a4c3065c10381cc90b3106417285f910b1496e30c925a83f7019c03581faa06703f481945c3857208d40e6413d859a04f42e1525f8aca189a92ec4dd0eaa1d4c30c91caa4b7187c86f525985662be292bc345080949562be870a8cc310943305253886e1b2c928c6932411493e2e6924da4021452925c6fb0ec149260838e58a48f0ff423e5245842e09ba921c30f1f01490643b8ff51b5d48fe25084a5081548f61cf840a83a3364c6f381d0a4770d0c91cc4d90801450626c9140a42348446b552378ab61b9a91ac43b096948ce26e915722921d52918c6790e11034e0698a8ca45f16640c5522b816e48aa916c06f1b2548ae16680b323fa08ea914c06b1bc5489e2d78638a44b135c7f4517f8bb245fa2e1c0b70395094e12985c2a437136417486e324351f5605d84cd0fa948563ae8b02a38f085c8e387f70e2e4852911cdcd0d15488615c8242a43f0b14390521d8dc61d5a90dc6130ead478e34f91558ebe434a7f1c20b02a216048aa81fe839308140af820081a7034c14a8acc81a7072406984cf05a2478c16f8acd0d3e434c39b8fe305ea0b0c51c4fe38fc61f047f18a38a433127439e41c98522034c0e4869f1599072616881c89613104c58452178bba1d7c8ad51a7884a469a0ecc1d90e7546368c6810ea42b085c3fb82e70e324662909c6a5048148460668d26a3f70b0c8fd41c9899e090408b81c90e6d47ce3ac8e2aa3e3164c1cc51e98d3e45da8f1cacd01a61a7c869875915a1034e0698acea3c316bc0d851d18d4604ec12051938d261c2233fd0cf05861f0433f504b8c4600b47f5904aa30f1cdc8a390dea2ab39cc0c65147833e48028a0d1f108f13f8e16784cf022e02a42d7872723252f0e078823897730e9430c85ac9763137430f81570eae156c0c54b9586860e4a590c13904752c0e309921093471d6c715484589ba3b6a3b7c5db0e69094e4228fa90bfd034e14880d283cb1374309914281d7012c22a40d3858a094c3b7821705ce45dc33c80d305be0bd43f087e3029a3fd47fb82710e421aec249873c81a71c6c11180d30ede085c8bb82cf0476047c33c825305ce0794075814d1c0a04e413880fd01f22c844d18b95160600b47f191b5022e02d45d84b219c561b4c3b5476f859e079407582c50ede0b7c17a87e30f823fdc5658a390b6e1c8c8f08b20975b1aec383476f8e36088c06982cf03ca03ac12982c523ca0bd43f187c1100a3fdc3b78b9517862c0c5dc85b723c51dbe1758e2b0c4a36148b3876b0de245dc12082b904321dbc10081fd0192058457fc105021d1dbe0af8173040a043c064810481d703ac16f81e504a60b141058aff0b2a28e48da82f50fc61f047fb8aab059e133421281170ede02a42d78b2095ff094c0f2820b0c2e03ac16f8739059e0b1438d876515fe46d417a87e30f823fdc909811701522c842d78661084a2eb2590c71f164206ba75bc0ff069611f2075c2cf03ca094c38d822301a603ac10b9177047619e408f853d0c2e3adc4d18b9516063f8c08b80491c0a435c07c8fea9fc713345dc8bb1100e21fc3924eb78c2e1c5426e8d8524061b7475b91e8977313342648bb1177216fc055899f882603be18783ba81d7094c0f2871b23ca0b3c1628fe3133e268c58191b505ea2ec43f184cd1fee045c05c8617084a082c04e91770cf2461c38f87652281027615982b90139000e077800301d53f8e715875d15fe46d45d68b239c561d7430a84250e8d2c86093867904812b862ca865c8cff1f8c17a42a7824a47f20f2c25303ca0b7c16282f50fc63fdc16682071641079616682530e36088c06981e5054e2e543b38bc3083e46a421582071e510a9e12982eb0e2a40243fb82c50cfe479417a87e31fee0a9a33fc20704a50a9e09991d083cb094c56881e50cfe16bc8f282cd058a)) (q (ReplayFast.packedGroup 6 0x1c2c2cc8169153a107c8d4842b1ec23f5c1278eee836f0a5c38540df84ee17d414b820f05a6179400387150e961b243a4901b01be07645658a7b133248cc2c787cf031646a404b8107153a10ac20f81b68f9f0a5c0b3909d021d09de00391d7052e083c2f280070da21b3c3e780bf09ba43cc4cc894310f20a5c1698ae9031646a413b4ae9852e04840b38c47247a1014205842b074a465c416839692870a5c1698889020e46a44a1818a9333047c09b81bf23891f3e00386d1041e1f3c26e91b921da09de046809704ee10ac05248798302043a3e7c5e5041e001c06f86d10d760a5c06982d301e2222408387cf2352242470088791287166421590a090f3062c6fd81bd037e18ac43c4909902a44aa483d2ed16852386264845483b34a244ce899903b2250a3e7cb5b17022f0416287ce90f335746c080cd1bfd205e9088dd48f9f2e045a082db0f9d2056011801d01951fae80791d909691cee6eb802701951c7e2f1869b0e6117962f280068daf061c0c280970b3516ee33982208b67131c2294579894638d2248c24d1d85122e1138e8a846303e470242158fd636ba0f4c2c504fa37f4803887883bf1a9411f41a5821a0e5a074c4c905a6078206fd0d1099e0b5438f40c383ba3b0a003cacd15a22a3406f800701a64b52003c00701be2a340698a670582434c86882d7225e0b7c33c8acb0b5e0a643f187cb100a133c14b8a7b04260bbc11881170152030c7b28ab71556110c20c83ba81870f441eb8f611e92107c29584911ec9001e06f8a8d01a64b540ef8a8d01be030c16f80d305321f843f18ff51fee2b2c0d28a67052e075476480071bfa2b3a003c2151eca385c53d8daf0916205c40a907b20060524000800701d1069610381eb03d205940b481671eda37547b38d270c5e03343158f611ad64ac47b540df81862a3417380df0e260b5c869901b0d361a3c0d292f111c2188a0d2cacb01a60694249c2c105862ba20d2c2df05ea1f9c3ca90d30d1e1a6c173871305ae406c868814d11c228e431186d7155617b47af915281bf4b8454680c3051a037c565814d048e075416f82c105ea1f843f18ff51fee2b3c6fe849319063b0c10a88df23fe2adc89c8ac11c26135c11590150e7e367c35e85f70b660692249c20705be0b0417a87e31fee1f847fa828d147216dc39185791b3d037e06980df1e06081c7148a6705be053476482990fc23fd410a87e31fee3c0c1038c97048e07543888acf11be28e42db849281bf0534764824705be1c440698b4117820b0417987e10fc63fd410a81d5028e1edc7fb87cb132e047464b8f03040e2bf406f84939b3e1a0433e81ad032a069206fc5bb0b62037c82342158aa2155439d41a5823a3a9c0a340df842a19f40d2816c81872a3406980c325aa037a0e2c1c5041d037e06f8bad03bf0a5c78140df81862a34069829725aa037a0ecc2c50f3d037e16f871125520a6464c8c97041e1f8416982ed159e4b845658a7b16020b140b68191057e29447fa8daf01a63fa40ec8ac109a21aec06f870683b33fd4388921903b1030e54682df01a6124c86885af175a030c8a58acb03be0bd41608a6683bf1f9c3bf8a510bf2402c55540c3a1a61a6c146824705be034c0ef8acb01864b8416082f4818743442d782d701a61f843f38ff50f921e543bf8a390186241c4848f27163a106405592b70c7235a403e856f227a063a061c19301852eb686882d7099e083c38fc1c5022d124e1468a8d05be4c442d78acf058a0b843f087e31fea3fdc38f87230cf2124c5d6873ca6232a349888f3b26262b3c16282e10fc63fdc8dc91fea6272b3c51c85b715954c4654692e1041e0b7c16082f50fc63fdc8dc91ff159d4c3e1628722a61b012c6f252c58d9610dc23b52258d961b542e651bd899241f26d6c5671b5941762ef91bca02f44f408b4f5f833e405a36bc29705ae3c9c36b85850e152eae26c92c523012c061098a7a844b1b541a6847c83c302dc08b40df8cde037c7af41df851a16140aa818d030e01140a041ad8f820aa411281ac818717e4912873b03be078431b86350186107c82e4af795ee2ebc58085b917812bde5d585b515ed2eae5d58afca2970b548a5530b85aa1a3c399530985aa0afa983c28d04e11f3e13e87cea60b14ec35a5303826e061a980c10d03114bfe14b859503194bf6012801f01954bee2e885e323954be640e86c4a5ef137428a91cb0c3e1d5a97ac6e31dad4bce10f8270845f084c11747bf89421efa978c207029a0b9c8104257842609f412b52efa2864512332c66507e21972177c21304fa0bba976c27d16b94bae09a92e98126063a757c4251d5d4b9e08f8121030d4b9636c870aa25f131c89752e3843a09ca970c0d314cd4b7e6de8458a5bb41a496dc4cb25b54b4e0c392d303191b5e36b8f26a3c31f048f052db8bc21a6c397521d85d24872793c4cb0e6a1ccc2e785e11e4d4b662ae8514a5af1a74397477780ca1ddc6bf52d594ce09f453d45e585d217920d2c1a5045d381610e8e048af3124c33c8bad202907d60fa8578a5a7011486550538a6a414a968c2671b09078e0f183d28f9f1f3c12d46618c2e1982967c6a10e1940462ad86ee85df0bbc808822ea59b14bc35852cb8d421452964c30b060a114a346c049047505460a882048d131a342768688a58f0b0c0d65135a26a) (ReplayFast.packedGroup 6 0x2e26309875d0eb606840388b7309ba3b6c264840b23d628f456c8a55139242d45574b7589ba184c76d82cf23ba1d742038405074e2dd405e9051188e1764099916896eb132416791dd00961a3487282b305722c4a5b9c4dd0e2a01c4264900f059e47740d0875d0c260a445c4907d096a024c21a8425175a03a45b982eb16e92eb621a8e7300362bfa5c4c2cf23ba137438a84c9201e2c5c0748b7305d62ed45bad01b1fd52dce1358de6963312f425d8b74812713740498400962f12bc1cf930d08a9024e26e83f523d6450a038c61309ba01c40498659080e0e9c25284050caa3b6c0d082cf041a082c6238291022e49e405e4b138eae477c8f647d5859e17fe80d91fd057d176614891c084231e0c8d741af945e26ec54381af1525024e03881a1059e1d6c3ae861309ba17fc148809302661762049cedb0126109c2098aaf15b228f410891b505b626e2049cedb059e101c25283a7022e024c05e45ff859e1d6c3ae85ff02660a442ecc241047645642ec8e708bff1f54329864d0c261ce431485fe907b0b3c0c7818d0272311c20584a50786045a2ffcf2f1e5a3cac2a2859f0a3217fc427883d0ae51f5626e861300e23b6c167875b0eba101c25283a7022e02f414880938d1a4a6473885350a5e197a038c09300e2177e2ef84250fa92c46252840095c70acc16c917715bf19e4357c2c52366487a038c093041a01c2135c06f00ce043a038c0930eb61d7438a807105d640248bf81331ce20a44120407181260b3c135864d03a2019c03886ae84d72b7c13587450eba184c26e8ae308020294257806f09022c3e562848315752b8e049826b056a0fd40f2901295bf1d7455789c9082e3c723bac2dd1a091abe099911284d7024c167861309ba446c3ab826b014a13f6033806f21dd09ae97e856700e6364c0e891df0b99020e01983552476020c082878701b61dd2049c0930e8a0bac16c82b3059e1d6c3ae86130d5e2c54835811709fa09ac32a8291226a08ec33c8ddd02e62b7c1cd8ae295d3105c51944fd881a109c57184e713b220bc1eec783251a28f2135c4a3162a09ac27e850b0cee17c433c83dd15be2b8e2098211947a0844803928c95bf276451e928d13b61f8c4df89cb1fee207a4edc2c3251a1f8c3f48ff710121c842738417156127667028a4687bb165c32f426b852209aa06bc39f1646133494283dc8127184c26e87570126082c06b441396f612245b54211955e28f440f8ad881af196405f81a1059e1d6c3ae861309ba1abc148906b0cd6045c108821b094a2e242008d63021e01f406b89db1c0a276456f8b1716222c4c2098b0e93b72c547538a3d05ba0b0c0c9928d175a1252049c61309ba1d5c1678715203606843ae8b7304220ae410c821b01260a444ed88eb1fd5276e05f875b0eba184c26e914f0d5e41ac08b84a5171236046fd807d01af2ba464b89db16322b8c06b87950fce4a3416d8b0a992f28f416e8b15192e4a343f18ff7155e105c76cc81f139537ee3ad8b15229e1d743098d8100fa041c6fd8ea7936a292c5248a29149a104c52b4dfb9dfa37ec702ca9313762a1c700d0b5145d37fe75f824d1ca937ee51e82dd058612547088f2f1d7e39542698d9f8aa239426c0c61309ba043c0c6806f1ac6194c0524d0585b6291264bc2dd03260b0c9468af5175b1f8424d849d02d92e9616e81c7251a28fa58cc41d082e2c625c4c427247647b420046afa50a4532049c61309ba1d5c00980190022032c0fe8569052204e404986af031d2dce30984dd0eae0b3c3ad875d16b70a443354b41905e1e0c14c4b15897a12ec25c8ba483b3120c5bd41a1859e184c26e8715042e0ba415f901b0eae1b743708b5b23ba132480781d903423bac58a41a189ba184c76d82cf23ba068400d8b4083431c5416782e9042e0afc8ee809f0c260e9486b81a083b3085c15f809f20360764143826f0d1a01bc76c4b5b8c26137417487570eb61d7410b82cf050e19aa5a0c61309ba0ba43ab86e12436102c203842706a52c76257840a8cd708fc335826b9be209aa58ac2cf23ba13240dc900f04861ab428a4b019012139a357c75b0eba184c2c586490a2a1abc1d292210b592bf620e84171711119e269846695e701240c74ae98eba40d457989ff162a42d45b946918d224b2a35ac51109fe1ad24ccc4c725ad21e68ab84dd10f2173c3ce494385be2b4243ccf2725ba0aac3a9408ba1a6022c86847498a6a17b239dc0fd02b209d2382c52d0a6a1c122f2c3d11e51174e29e86b0800f001c5664277899243920ecc1f304cd037e97e873b0a29001e0038e2b01bd06de146814d07a6341206fc00701be0a5c78181b71e82179453d9157049e09447618e5900ea41520dbc1b701be001c14b8f0301a61c5436986d10d9e09dc56588dd09ba1d242cc858f153a107c794842b075213341cf92890fd618643ce923d0ba6311c1a9801d03b11d2653d82971e061d24761818d0f9f09349244749911248a40874277a29e242453d8ec3049a39620dbc0d3000e037c26790d321a21a6c3478277036e001c38a858511ba13743a7900f229109de26782d70da61b3c37a86f3202e4a0a0ecc4dd0da21b2438a81d90b32163c379906924661e741d282ab0bde133425a843b08b213d408b41d9852e4b4c38640df800e38ac06f85e514f62b2c14b820f05a6))) (q (q (ReplayFast.packedGroup 6 0x1392588cf9910492b8e26a901493b30acc155823c91a3135416f82c315e919b602b8e02846b1d941688235005219b244bc4d505be2bd23eac8d11f790fde5a084e687eb008c00a80bc83eb3b6c3298407080a0e941d3855d20a202f2051c3f7014619140fa863d059a185c1fa81d087ff047c44b43f783ea0b3405183ff0c12183c1fb86170c7a01c497e8295046b27643b241f9899e1cda0fac1f50faa028c30b863d00e22b8c47841f58faa028c32286090c1e0ff41fb86170c8618fc31e8b11073208d416781f520d6045c25184a7031a46940fc80df04ce4942588c0a307fe182430783f70c2e18f4038876505a24bf44eccf4f099e0c2c80b47d5814607d430b863d00e208ce14a82330ec9028e05187d513b22e244ec8b110145276605189d9116a40224ecc7d5014601c44ec84250c9a23c4352907f13b527663ea80a313b22d945c4c0c9018e1a946f0824108b210d48414b6581462764588c7d515c71a9408782cf221a462c48449d98faa028c0388ae313b2197c4ed87650d56176c83f4ae380e2028c32488f093b70b3c8ee49d98c9e23c695e87648fab028c03882950faa1d92468cd45118f0dd47c048b58bba4af23eac2cf23ba4af43558f6d009611621fac06f021d028e051820d07e917662ec8b8915c62d922e1cee31eae21ec7e243f587ea028c16685c323520a545d08329118e22d411d826b021e0acc15c82bb042e08640e5810502264aec3ea48c78266028a45ac0b7009d170e05185c3041201c43b285dd059a133c08b81b51bce01bc0878233850e0bb411945c381460b340388765099e045c2ee87370b860a445df8f4a83e707cc7c5835d1f4d225e09181cc8e5307cc69685d786b634e20f9c36906ea3dca051c3f50e520a540f9864f0cb2028c1f2c39f046b428416784cd21ba0902051c72907ea1d7c0f9864f0caa19641678b15052a043c13590e50cf21a8c753820b20d6032c4ec81170146129c5889201213a062c11a82bf05b22b8c4e58a3f15462af424489da83e71ca414a875f07ea175c21286530e5607ca0fbca29038e28fa0f9c2cf07ca0fac1f78295021e09ac82080c7031a063c09c8fe303e607dc2ff88d1112e23c446391b511694106167906b0196045c05184a3094e06340c788890e1211dc11a890904d241027f1cc73179e31e489d8c708baf1ca41fa8fe3073e43b432485d70b9643ba170c2c505c143be16784cd022e0e7c14a810f04d6379c58b818d21e207cc84e81f7253a100401584d9020943b614a865f2142435e37d82409fc71ca41fa90d70ebe2eb43248295059e3f8c08790e5031a063c8e881f7046a3e842f850e5859e41fc38481171ac62c427f1d06b022e2c440398353021e04047f150d78e52165432f50a19e3247ba84ec3070ad6389c9298514a0ff4a646f250079622045a7f1c18d0cbe2eb482a4b7d8afa162437d8649047e049415c924c8e530fd4038872916fa4022682c4391a093b6616e928c9b170b0c1704b7d85a20a4426781171bca41ac7f18019002e091439391868e531d942128728941b12ec25c8a0c84670b4438984cf057e08cc39b4b6382024912438ced913651cae42183290a760902394c2d109964a042ed90dc87eb165c21383f507310fee25e84b916f90976438825c87eb1cac105864f0b2e109c394839b05260d1403983fb07ea2d8c623818b1bba450c8d04b63842e032c8bb80a30d261a8c90080de83b30764590c2df0d5d07660ec82db0d5d2c3681b872083b32d8c0ec8b0c8e531cac2138597073601c43b282d1068601cc1fd83f50416193c39482190cd91ca614882d11642362c3948de7200d362e16892811bba08f2395c597084e0e642cb872b0526063c09d8139162e109c32f83f507f60d14183839b1b1637742e589df1b5a464a395c597084e0e6403884270b2e197c1fa83fb06861d9439587271fae0a448bb45c3859a170a803c2d1200e1cdc8df86a90661414600b8019206b0b4480bd0df0e6d2c462508b10a01713548b14f67802a3d9a804c0710ec93f5e10c8fd6a00f17542ed83309faf0aec10d92349edb133c2ee85db1bca045a7b3c04d1df604127afc2cf054e08fa336c7651e9e133c33687369e9f1d943768f4e9d63222423b4ea7823e04840c54b17823e2c5a702c32d002e14526fdcf2f1d7e39547088d9f1df9360651b8ac70b7e2aa2682c21920fd2eb627c90fe971712f425d8a148027004c00880ca8bb3103c20e85d896cb27d420b8b649713282420b8b8a96e702642244b1782420612589c53723b51b7617486dd25e5277638a82171d61259e26984e28bb327dc50a89dd03b30b7435741a1859a04fc29791aa81d707645bf40d78a720902049c46b08e501c63ad875d0c260b3c0d0807123ba1764327865901ae024c0748209036a079490084af16e6101416784dd0e2a13248078de108aa19e43568699065a495c1a1851516260b6407588c30d5e23b2075c4bd0976259a049c2cf23ba132430984dd0126101c25783a701d602f2049c2cf23ba13243098b1701252dd625e84bb156117663098b7300e206841488b75084e194c5c485d9095e2eb264bc4bd243d1f5605982cf20361f540dc922a975b132416791dd1bc2115435687dc8bb3137438a84c920fa102c71385d8971306840388b73059e0a445ba865323ba2e241e1804315e5) (ReplayFast.packedGroup 6 0xd6478643a187423e541ab8fc687430ccc1af8dcc87073c6c641838a870313144298ffd095212c421987eb07420ae415a826f0eaa1bba11cc23906aa1fd437c86f30dee3dbc7b2858f0702013402580471c2e3a3c693860906ce1ec47aa8e7d1ac6205c87c8e5c870337c4693837906ce3d847aa8db907020fac6b588171ed63754018805301021e1c839812f070508e637c86f70472349c40c81071cb9206637b86f919321fd411c8d2707163d547b286f31ede38f40b78ec90aae206240bc07d1ad6205c06883eb1ec10e0e74781751e0508e637c82390fea1be437b8df71eaa0e0c6b14e3d888a385a6fbc6f70df238f46fb8ec89c7b1be437b81691e0537de37c86f71d4a01646fb47f58df21bdc3fa8f029bef40bc70b47f58dee1be47a48f650de63dbc71e8d271eba1fd43c680371bee05a43748ec89c7b1bdc37c8df09b9f155c6e74df78df21bdc7a48f6506e6349c6f8c1811e05374e7aa83591e9137367c483591f4936c67a48f9b1d2e398c768824d045209fa698c68b09e64242685cdcd026134267a68f4306e6348a67dc4c10d061aba674c2df09ae42dc1704bff9dc20d647684bad9a420d646914ba39a6208a46904b879a120d646854a07970e281c2078a10970f107420b8b8696cb13545b24a03883610845014b8980b63f541148f6096fb3a8c1ac8e96963b135416282df09ca2094413882f1fea3fdc3c190150e420bcc35d867904f61c2211fc217050e08fa04ec21b0c460272589c2c50b6e3f2c9464b118d3e2e2243cc75910f12bce58087e891e30bac3a848898b9e0e82423c5e10d4e1cda41ecb1308091efe14b91968f271a948cf471f806a4402336c2d50e3d08c614582308c7b067c8dd461d859e4432304c03d226d176606392a28b8318748a3459d806a016a285c4cf22e9115625e904c87f3120c55343f589aa2c4427143f39a5a0db46a743e585961c821e1c10120b109a63778708846b29c46d78a9484670a5490941f7890e12244b741f589aa134c56441b58a760cc20d0c4d51399028e25984068023004432986590341020e26c84788023004416680a300e2020c322864f041210143df8307022e06d40de8233021e06bc03b922a835f0b3408f81250475020e04181a180220a448c140838022028c038863f080a1efc183855d0caa0b3432483ff0c7e06847a58f6d0a1640d43b287010df645da008c291014601c4041810f035e109421386590c86193432992bd0eca1a948c582cf0b8248fc0fa845708aa1ab419680111ecd07d62548b1c835f0a44041810f014601c40d7863f0c2e19140fa87b3111206320fac08300e2028c0d7863d11e106be3df8ee908ae1a94355876481070a4405181f5010618f432186170c1e19140d7810f03ee0f9411a80ff020241540c64235859e183c11a8e07022e0fd400d8105042e45dc3468ea7017a009c937423580ee0d4a0fbc10f059e0e64884839b06860d1c1fc83f31ece1e4c2668fd722ee3a9c3499268835f020c0fa829100e2182430786430c7a0b3c3b284cf1712414408b86a90d2e06bc1f280bd004a009c8c441af87320d0c1fc83f30469020e0fa82910146020c0d784250cb219340fb810f04d2494c26c810121e63a9c97f91a5107a451c94d4269821e0b3c2e0923f022e006c1fa8105042e4a448bb8df11d4e4bfc05e869302aa009c04f924c83ef0a440d784250c9a19640fa80a300e20b3c3768765021e133c5c481170d521a5c00d83f503ee041426c8bff08162bcc1e141f7842e4a440c680bd04d2027c67441af810607d414880a300e206bc32784051dd21efc167810f022e358c03b81f70eca1c2434986a30b3a0e7c8c085c19c4e06322cec405175a16741a941f7859e193c18385d50b921c9c9459209031a07662b58514835f028c20283070f7e020c0fa8291059e0f94087811707ea358c03b81d90ebe1c2458a86790d261a8c2ce8e2706a6041428482172346199c948823b05b2176405e8127074e101c26884e5104e20bc3e08783035e4a340fb41d98f7e0b3c08b83e500e21d945c486a90d2e167458781d88b3b101418384d923023bd41d380170179076620280771ac61efc167811707ea389c08282170cce4a4416c80bd074e101c26881d907bb12ec25c8ba283b3138c41783dd1521020e0fa80a3084e1efc1cc834706860e6c8849257052201c43148223059e043c08b8f6707ae197c2e0875f0f260ea41cf831d016a3db47af823b0cf21a4c3788ea70416057c841851501f2167404181d9097a170a0ecc1d90b872b1c2418abc83b3076454584831511020e1aa866d0b86020c25e81d913751e4e6ee9205066117061cd87bf059e045c1eb839906860d1c0878f672212495c11187650e362e24354869706623db437283a9073e02d411d8ea702be420c86f80f90b3a2c3c041c399068e0d5433687930b86014c04480830f0e38f471d88470a321702336cdf51b6233ec6e9866d1bed170e3c980cf0b851e4e6928d4f1a2e1e4c6ab41f58522028c03885970c7e194c20283071dd21efc32482cf16fa1d94087811700ee07d426c8e0c9edb04947b64b7d8dee1bec9048b7c9f33115c22a86ad00960cb2589d18106a50f5e1eb8b129edb0ae410d924c9e9f1a8c09f85409e9714540cd924e8baf34b42eb8d4e977f12bc252845697130b4439b4b65a2c2)) (q (ReplayFast.packedGroup 6 0x303c2308e50878f0fa464f43c186ca31da1c4c38906b60d94650438999660dc464e4385871e338a188c17302f631e20a3c17b02e631e41e0817702e605840bd8146834f321c0328c58828f400c15b82bb18ae31bc2a581a704e232041278ddb1ba2051c02e8c7317fa011438a8c77062231c429f838508fe0ff41968b53169e31f42fc87b3169a3abc0a0431182ba302a0d3d00318de069c41d90391d56309c6d18719096612b4253811f18ee369463983070ace358c6d683a1071214e429e8c7118ea31ec1888c7e834f047c0d343c182ee05cc0b0817b023e20e463c8c5718de069e1e08c8118ee152c74e8c7f0e32069c638857b1dda20b463d8561071e31f43178c748783152c2bd85771dda147463d8c7107420e3c63b8c751f6618bc639856318f90e8638c8717023e0c1429f85148623148422083af06210e362a4854b18b90e2e65b838f19610e1e65a8ca306ba2f7a1c1c38306b60d946b743839ada0dc46b84381882a16d422a4283850628942df8a10850716e42db8a14849714741ad8e2084931104293868a83cf152c2bb406380c611941a040ed8bf21cb2058c2cb0b6e1152057c39f03cd00e606e803d01ce1e6c32b90030f6220d4098400d84721be437986f706aa16540068039015e02c40bd816f1dde3b4477b8ef31d02149c220804108da1ec43f9905b063102c637b800d03ae02bc05880ed02d23bcc1b98d1883af1fd46938d4281db1be458b86f706aa165400680af103202c42c7855b060e0f9c6b58d1917da389c03c83e10d961b642358de30a2a12d42e083cd085502c676881691e1902be37b86f3047200341aa80af1f363c340c081750fea34d474b8f7f006a358c3c7824d1cc502be37b86f304720034057835506e60d640588d631a8606043f540b18dee1bcc11c800d015e0dcc07680b102f6075a076c6f70de608e400680af06e6357c0c08f3e81631bdc3798239001a02bc2208373016208a40768d0703023962058c6f71a22060474540af86aa3e547f280af0fea35647d780371ac639e41268d6b0f1e05d475a40af83023cd201cc355081a20641d0817b030205bc6738d6308b600e479a836b1f363a5c6d88e630fa2093403084f11f461e3a01cced106d63bca006c6f90dee003401c80af01623bcc0b48f34816302c41aa835f0496358c124424b9a9a05bc77042498716043a058ceef02d23ca2057c00d06aa08e42c786f90de61bdc0578d4d008e05ec7f880b117123f5421e80ed020e39d2058c6f7001a02bc6a681811e6a003437b80af1a9a06041af8382815f1bdc379800d007202c405782491d6a05d479a42498dee1bcc0068039016202bc124837900b605d4794424980720e2c37b86f3001a02c40578d1103af05d468f40ed849a09fc3e880ed200620d2058cfe51faa0de41c58d5e815f08e437b800d00720d546b180b1049a163c1148529015e3fc421e827f01db1f4c3e8885f200634c2058ce751cf20de41c58d06815f00bc3c74039801a0c141aa82390b1e1be4379855b0dee0ac438b871919aa33d4664851506f20d7c08f812125162fb465f8c5518da339c6b182290db230ec126890e801b0c141aa858f0ab61bdc3f7800d07d600e405782b705621c5c15e8719180a0fa428a8e0519e2047c09083c903a63154636820519d606a40ee88f6815f00341c583551be100e63f786f70072359c0b48d6880731fbc37b823906aa00346b18d610de6360c0a1824d007200bc026878f1ac900e66b1858f0df21bcc2ad86f71fe20cb41c683c707823ff41c3801f07d20e02006c7ef0dee00340c08d69001a060437b8e171d8600340bd81810dee02bc01c8e8a815f00340c086f70de608e40578f3f0f9e1e3a057c17b03023b4a006c6f70de608e43f78e3d001a03b401880af05061eda057c00d0dee1fbc07680310de6163c11c8e171c7a02bc05882470f1e0922057c031015e015c71e83551fe23c646ea81d7045214a423687af0f62218c73e8081019a092c0ea81491afe13cc7d88fae8497092c1b380131bd5092e0098df88163003437b87ef01da165470b80af01620f1c21e80310dee1bcc71e82391ffa075c115868909d613cc34588650ef6092a344c03100ae42440a481d50f020d9c7378689010203344848dea8f0300c473c8689010203344848df88d1300c43c38283a0e6092e23682499baa05d46fb41d79c7e0d9c71640ed9afa0d9c6b940b186aa10aa057cef306ce3b82006c6f70de638f411c85951c2e1fbc1aa8be917d635645f68cf91a32350c68f81751baa08a429480391b2a04c41238249049609343d487ad0f5e341c8018791207e212c4318d7f0506075400681cf087a1a245df82c5038e1f8483a816d20fa075c4848cfc801b00e41d483c91aba06a4006809b016100361e48d5d03520ea42068d01007211140768689001a071c3c080ae9c871e443dc4d959b2a374270bc16f02d2385a71ecfe51abe0d9c7dd4e179a3e37de78d83671e6937c637c910e9a9b35346f88faf06c63f1a6f8c36706f23e926a6cd591a9a0d7c6a14dd59a223ad41b38ea287430e847d28f7f06d63eba6e6c2270452390a3f5cf350fd63c6a6b5c3731e69349e7bf83731f5d206640c8d351ab20dac6a6481990320de41b98f8890333e541b78fc6902f00d43c747f58fea35641ae8f948feb0d641b38d348fd7) (q (ReplayFast.packedGroup 6 0x32542b68657190a1b1e363851d0aed1dee02b86c7908239f437c465780da2f44256811f060a129c38c84b30a7e36b46438c0d00664474645456d86ea0da46428c870ace0e82278c06d03fa2f4462c80571852018c0ba8c8d1d7a1ef473e827f205e30321e3c51d06ea15da13fc37d1915092e018851921ed07f6031817500da1c6438b811f03fa1aec125827f18c6015c81587b70f7a39f42788ca305fa00dc0438081070e0dbc1838cc310f6088c2b68657026e0f1c28a46578aaa0474865814119b6145c29c866919ae411c2cf83e919b115b60248bf3019a0fac60044f182ea318c81587bd1cfa1aec1d08657078f05d46318057037a2fcc0188081019a03446008cc307d60fc42b6427f80c607f412583c704fe0db43638c650a3218ac278837d18c11b1e13f836d0bea151c12586bb00ae40ac3de90031cfa20e4344887b04461b1c37c8ca48d8f0db40ba83a10ada36f40de8bf500620024040837b019a33141f58c0284ff151c1258629041a09fc2bd857306f60dd41b4851909da195c64f86591959195e3638dbc89db317c62d8c5d224a319213fc839107e2104801884b1cfa40ac612805504a209fc37c82231b7a316a1e3c1fd00c6092c32b83c718ce191463643c7878e015c701837d06ea13b2363c22310f5195e1e3836d0d8e146432b8c648d8f151c2b98839200613c41bd902b0d8e319a278c5470ae613c402b84ee89e3210473e883909e230941288ec708c231821e3c5470c520db432b8c65184a319c28c863100aa1b1c2bb88391082368c73e88230df20f1a363c37506d20f1e1e38c5c86db1c64389836c8caf015c6ed900310721ef473e854710f6088c32b84ef010e00247768517005e05040df81bd17e9195e02b8ddb0f7a39f437c837d09db0da41f043c78ac60e841e343e19966328466785630741092e0ba806d17be2f345e4824b07c20f045f1856317aa20ac1b28bdc87c33af480188390f762074127854b00da15cc27686c708c22f721e0c7190e2618a43158be106db06fc8cc424b9d7a400c41c854b00da1c6438b811f07422f4c28e880d049615cc1b68bd517ae0c1c28a853917c218ac1f48be283fb018c0ba806d03fa0f045ef8bcd17922f9c2a58eab0ace400c1d0883917a636645ee43c1860e1c6425984ad094e047c1e08c63184a31ac02a85671b5a0e8429e8c5b18d21be463086570f0d0f0602b83e10ace337461c8eab0f7a39f41e0837d19a51be61ba8ec487c3015c18387190e2e047c1d085150a2e14f41f086f90a96015c8988577185630dc617865710751be61f08ca319b600dc04387871996195e81c8f5c87c30f8465184f386e6332a1f0c37d06ea32820fec06302ea0aec15b826f00da07f41d083111a06195c1f08bdf179a40345e943e18cae13cc1f046578e2e1c546188c39185a30ac1c686ef08b60cfc772824a89e7093427988211d5632d2279c7170e2a1eec3de8e451cfa3b1c043845b006e1bbc65543e198c6317489d8c5a83fb01b4681806302ea150c0fe8c63179a309462e836909e60f843c244f386d2021c0198c0887c3368c1ea8c6083fb01b4681806302ea07f42b08cdd17ce30e465e83691d561ef473e83c1810e00cc60f41fd8a8601b4681806302ea0aec15b826f0e2a15b40fe824d179230c4616836907c2141477383c087c312b4258847883fb12b425884790a86422c80188390f76212c27c817500da1c6438987150a0a195c0fe81d5040e082c2f583e109e62f7c5f18be10d131464315857287c3150c03683e117be3bb45f043e189f2150c6c783e104fd195e2a1806d196a195c74e8cbf0de232ea32bcbd507cf0df465941fd8e2a14142a1908b200620e43de8e7d0f76212c72284f902ea01b41e081fd0c5208341f384f317be0d940a344f380da0da413f8387044636f21f3c06d0af62f7c13f808707c3088c017814087832f2461883691d3a30ec3788c3683fb07f41aa8e9283fb1c5438983c103fa2f8c66c83691d8e0a045a88ce916a507f638a83e116b207f45a943e18bf22d340fe8b5687832c1458381fd88be051e665836917b9018e15d82b704de01b425684b1023e063429981470782150c2c285810ab21574240806317ce32546358c39197a21d466940639a060adc15d826f18de31cc15e82b703fa1c540318c2518ce09442328b0b16b217e45ab40639bb61ef43fe8063184d0f26656835d17d90f0608f82bb056e09bc036818d0a66051c38c87170742145418382bb056e09bc18883c10b320f845e88c591852322c64383c919090f8625684b1060e12041f08c2518ba3184635845d04a224b21f0c30706220f8461c8c2f1f6630b21f0c24d12710f2601b911c878312b4258830709020aec15b826f0e2a24944a689570d823254635824d18710c461888bdd19660d74650431186222f4c1b38c9c86230d641b98bd4828f1c6438b84ad0e2a156c37790eb0a2901b60b98147062201b41e0856707420f22072c0e519420db466043c998ee0dc463843c1878231ca0bbcc8b06ca321a036c1070622051c0bb817302c201b41c683c11966321c62e8c2d197a11847288c1080db05840bb81070622051c0b98045023e01b463a837718ed03961b88377193d01b61aa806d095a12c423d835309f2150c18382bd09660aec1f580e5005a029c3ee8c7706e232ac6158c5b190a) (ReplayFast.packedGroup 6 0x4ae08e806d061a00dc0a28ccb0dd21e1c81c81bf19ae148c0958c16837f1c6438981bf0be20ea41898c16828b0d546b18386823b015c03687170e2a13e429e853f194600dc0a28cb5070e155c08e908b048e1bbc22d87f11995051665180570e321c5c38a8d6308ea0d543778247023a422c0a2855103aa336431386450f7d047601b8e6481a30e341b6800903fa018c38c87170e2a047c1e383a119460bf406883070a2a145c29c853d026e335c66d811d08ea1b9208ecc63023a0adc38982bb04e233742aa824f205619a43eb8b6115de16c427b40d1871a00241e383a118c601b465a838701a213c638b87150dca1b9c22d824707810f1e1b68009071a318c38a80d10ace32d41e38505048e396c276c36719950f1e22d8ccb0fe200cc60b40d180120e34631806d031a0db40fe84b3095a0adc15d827119ba093c1e3820b19be19643228cc313e603448a18bf2878f1c4c38a876319bd0e361b684ad056e0aec258811f02ea14cc125838d0b0a16042ad858704e213b423b83c70e2a2d3c5cf8b910d8233da277d0bb16d513b608f8533049631cc1b38cd5078f1c4c38a8760871b047c299824b02ea0db40fe806300da1c6438b83a10a2a0e3464e803706221c5c38a84ed078e1bdc65f44ed98ba32f41f3d02b0f7a0f8673e86e8871b12b415b8715057612c41c6835d07c209c464083e70b32255c49286c108ee25321f3c71507ce26bc25684b10d8211dc4c543e785760adc138893887c30e341ae84a709620f8437b86f30b32114c4a58cd5088233d21f0c7170e2a0f1e37281010dcd0f067298dce871b1c5c38a8c5b0aae0e3465583c10dca1b9c22d824706223744750910a87831bdc656438d98b640ac3de87fd1b8e32821b6c00900da2f7c0ba8bce84971c6438b830725b10026036800904962f345e9806d0a962f740ae8bc684970024036856f031a092c02c8edf06d2152413f838d0af509fe1b480591dcd092e004806d0ade06340fe8063023e092c62d8c9d00ae152c13f902b200620e41e0837b193e0fa46538689194a19441b643c18a96380c1c6ceed0c520db4652427f993a1c5c38a8cab078211d42b38d630a2e1bbc1aa82470295092e036856f031a14741ba824b207220ec2bd857703ce18a42a2838d06da319c63283e90c62317a125c1fd04960dd428e83c71cfa21040f3827e878f07f412583c704ff31a47ae8c6084970dd428e80370e321c5c389853d04fe151c2bb883b1072210481c90031cfa3fec18a902b087a0ea435b8139026617c4632824b010e2fc40298de517f509fe29e83750a3a1c642598717095a129c08f827f060e14546d685430aee210473e83e084ff0dd428e803718ba079c4208e7d04fe32ca1f0cc6b078f015c37c43c18e3212cc25684a7195632741838dac84cb36fc7fd400983fa01b42b7818d00120f041b4805904ca3024019902f07ce39f41b688410c5215ea132c36900b20ccc1d0856f00da0f841cc8f1706d200cc1e38c15182613d47d98c19183e14642b0826518350f861b483a1009a0f8401983c7182a06f41e58fb31bca307c5fb8561110e306a1f3cc650a32361a1f0c36920ed0f1e018803317dd0f06004806d0ade06340fe8bcd00da0e845ee83651f662f9c2b08be307823aa2004c3a10a8614fc182806d0ade06340fe8719096612b415b84a70e2a0aec08f8009179a2f5408e8dad0ac609c45f38be3049e0f045f683c706da2d7c49a8be10a32167c344883b208e1af41a68b56878f0e842a1806d041a193c6de8be104461a246f4883e801301b42b7818d00120f1c65b836d0c9e32fa1e3c00903fa01b42b7818d078e14fc1828719096612b4253811f1b5a0f840df836d1b7a193c1118c6d10f633da1f0cc65010a333402b837d1c0500260fe806d0ade06341e3806307ce0e842b184ad0a7e047c18284a70e3212cc6d680770a32150c27683e10ae6319c63088391082167c1be8fa91cfa00240448bf11b72317c0678bfb2112379a276c3a10a8631ac669837d1dda210473e8f59183d0f9e0fe806d0ade06341e38c5d07ce210473e8cb31eb230421f3c3e722450f8675d902a878f0e84186862906da0f1c62e8cb700ae14643158cb90ac20f8465e43c7874214fc1828719096612b4253811f1b5a158c1e38cef0c5602121e3c3a10ac60c341e38ce118ce146402b83e189de0df41f043c78a7e0c34315862f09da33148158db90f7a2fd473e8031199a09fe1be86e883fb01b45e88c5903fa32141d083c7190e15742b1818d191a324427883a10aba323413f88411cfa322c7ac8c0c84ff0e842ae8c8d04fe195a1e3c56d078e32322b6c1fd190a0e840368bd118b2015c2b78369031a15b47738657a246323c1b6864f193115b62a1862906da323c7738eec83fb07f464383c7191a01b489d8bd0878f05d463741fd8e321c5c08f830703fa323429992d883fb316408f806300da2f4402b81fd192a1554183856f06ea06341e3856319221dec73484f18c5218ac1b68c8e878f14742aa806d17a200dc17e8057023a1c6438b8715023e145429c853d191e324c1e38669107620e482390392006167c6ce8149192232240ea86470c4d07f6183871909661c5c25684a70e2a358c23a85671b5a0d5437786e50a2e163c123814b1919018e036806302ea07f45e88c59191a30a402b854b09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf424289630bd226742da8d3c825700141aa850709fe0c1c01083050e52353c2cd843f066a091c09586fd03ae003438087811aae1b0412789811a2e361482a412b866a10fc1aa84ff0a0e0c1418387291a9e166c002812b090a075c37b87591aae1b044c0412b8a1a13fc2f48d5102560c1418584c908a50cd621f850d09fe0cd449589370dfa121449385e9127a16d46a8433589fe141c1aa8305060e1ca46a7859b001a13fc2838355060a0c1c3948d4f0b360a34692843f0f36355429380051a720cdc19a8d570cd2168439c86c510d221bc42f87d70d16376c1148d1702c6343a2d0c4ff0a0e0d5418283070e52353c2cd828d0e0e34e40028d571aaa19a421f879b0a4e0cd43ee83110b421bf4446897513021d9c17d830906161c6c2658685096a21741f68fff0bee354a2d0c35508561f72242c305061616ca21fcd550f36111c67f439d93b2199a002c79b060a0c1c18884851aaa1fc4406896f061e257c00284dd099a403a002c79b087e0c3c4c284b9130e223c27f850706aa0c1418387291a9e166c29387dd081a34e45ec8bdb05f6264c26a800d1062355c41288290aa619a43ed877f000a168c2d08632800b411c40187f9073a00141a0480d890a0c1418387291a9e13fc28383550b360c1c18584d910191fc627f850706aa121418283070e52353c2cd850d06161bf422984a1098e17a46a8880d0fe112163cd850d09fe0c1c182830b06b212140fb86fd08a6131c2f487f11a79121627f850706aa0c1c3cd835906e234ec2cd8d3f060a0c2c2428453094220360068476890b13fc2838355060e1e6c1ac83711a76166c22082970786348c4958941060e0d641b88d3b060a09f40068d410cd2093c1248d1502c62e1a0fbc1f7130a12144b947fb83b6075a3fac3070616410a3f8c95f130e16d44c6479b860a346c1828d2d060e34a41b28d2f02fe05a40ba8d130f362e1a391c4dd0e451fbe00388a48f370c14690835509fe141c69683071a520d94697859b03ae00340ed8d3317461e6a3f5cd2906e234ea3eec307060a1f746968d3906ae35123eec307060a1f741b1836f1ee51f7618383051f020d747ce46518dee1942358c3050d611f4e802846c8fa3246449b89d9042e4c1a3c8c631060e0c147b883711f3e060478746318c620c1c18287908f9f3e2c0c08f088f37093c6ca47918f2234a41af8d2a8f230dac1ac8d368c630dcc3184781860e0c145d68d248ef70a1c5b14743904e139a391c3070616447a37ec4c525911b9618383050d8f166404b83968d6332848074657900e0eda328c5070a221d0c3724631860e0c141bc83671ee117c637f86b08ba7010c8f345b19e66119472a450389f2140c2f6458786aa14b42ad8581801a166a124c5290082342c124444f80aa113a2bac51f0ae915b621892671e3d1546355823e8a670b2c2db84bd0e451476020831689e71b5423b44ed88be30ea033c0671bcd13ae20b8bb2865f0cbc65c43c78c5a17121d0c65902f10e3632c8766870f3b748138d9886db117481687fa86271114607427f8c8e05c2136c059205d07f638b87150ad2098437341798e261c543b341718e321c540f5925e82bf042c5f6412b92b625d42da897a823b04745ea8cb106f232ca08ec11d17ae0d7c5ee411d86c60d9c660406d9b6a2f5c1b48cb0801301b40048163023a09fc2b583a10256057c2798bde82bf0dd41b88bdc82572f4c651837d19410476095826d023a05e40b8800902be058c08f81bf0a7214f40fe423780aa1be20fecc79046e31ec0fe8c74846f00dc63f857b18ee41b441d41fd8c560fa463e41d987d233b208ec11d025600240af811f03b105e60b8800902be058c08f817903fa09fc2b581bf0742145c63c86310aea20ec81c823718e109fe095826d8012057c6394237806e36720ecc53f03b107f6004815f03fa14e463d41fd825600240af811f03b331cc0dfc7190e2e0c1c0ec417982e204ac004815f02c61c6438b811f0a860e840bc81bf196a335c18385390a2906fe004816302be05c42a183a102f2151c095800902be1c6425984ad094e047c6398c8118f60c1c29c8dac82f305e43188c7882f331c42758037075e0c5481c883b0af631e20b8c00902be01b45e7412b8012057c036812b179d051625e8b1c825700240af816318f200240af87190e2e15241b4812b060a14fc6e2827f1dda15ec31481450e321c4c63d912d18e905163178c7c825744ec08ec00902be31c2068c7170e2a15a413686ee80631c5c38a85690dc90026004817118ae01b4018800902e22f3a034c7170e2a49b2026cbd706ee2f72018c031001205c4026837d18ed018e1f48ca6809b00240b88031009a152c02b86c718e10136018800902e21c642598717095a129c389811f060a14fc02680631b5a32048bc8c7f046e174c37e8c8280c7015c639909b18163d6463b404d908239f402b902f181500c6004817902e231e2004c06d00c607f4004836d071a063463180d1023a33740a2804d006204ac60b403199ba40ac3de8e7d041a06f45f98031037e3c6438a870900d21c2a0dfc3550dd1051608e8ca3006e337481587bd1cfa015c2798086825720dc43d8cdb0446432a08ec4ad023a047c2538719096604ac65183051b5a32d4276812b194612b408e811f094e1c6425983051b5a32d402b9097182d) (ReplayFast.packedGroup 6 0x3e5c083816f1cc6387c8818bfe80770c1c1828dd28057006422d8305061623840fb402780320c1c182899b131612242b6897880430c1c18280211eea0ddc7b8402186ca0d7c7c14019800a0c1419b80190256060419a4019800a00640c1816f03020cdc77e8ebf00421ea48018dd1020e37fa010c305000a00640c08f0902f63a1c0c18efd2126384200cc337000a0c1401d835b003205cc74a401980be068c0158305066e00ec1ad8f8d004237641b08307000a0064184830b004e06a4784838302ce02f476783cf096a0fb47c7862b0b3e077483883c51afd017e19b8305004200ec1ad8dd900be15240be8e950396002c3d48da306820cdc182835b000a116c0828f9308ca041c73041cb860a00f470e417d866e0d6c002830502e705cc7844105860a05f40828ece82fb1ea4801805f0a92141c2888305029237440ee82471f1e1bbc3a08f94807700841b0830500560cdc0028f8b1bea3f642918f2b02fa05cc0b38f631d663bc40208557007636843d490032122041c73b403b8aae0c147c580410236148c02f82fb00320c241858027034606a46bc80bd07520f3c25a83ed1fb6167c0ee8d7f0f6e1ee43de903920e6411c42787fd063204c42368605068210f41118fdd0d7a1ad47f086f11fbd0086010803b07e23f6a01dc30500423e2c0158fd90a4600ec0028361066e0d5428382fb0a22153c2cf8f2b1fc205f40b981671ec63acc778842b0236010403283ef0752403c1e78d79035204bc3d487ad0f62400c6d18fff10921fcc6e88ddb0682171c18c82471fbe116c33d86eb0de23f72010c021004e032c19b835b060a072c1f88f8e839707540158305066e0d6c7c68549000a18ac2cf81cb1d9e01943ec41cb860a04160b38f088077109419b803b0cb216041ad8f2a807700ac0028305020a00ec0e581731f2a0cdc1ad8d791d663f640d481d6839700ac332403b805600ea082c0051ce600ee106866480570d5401583d106ad00ae2258425090a112c1e6800506120c2c2a984b500560fb47ed81811e5d00ae184844b079a0c2c00284850aa612d429384dd09b20fbc0158d791bea00ec04d81051cee38ec06e8f2b066e001417d817302ce3acc778811b03ba1dda082c107000900ae00285f5066e06040b781830056041c2aa86510f4e434a015c005030605bc0bd8181004217d419b850d09fe00ac2f582d30b0e072c1e981050aab16c46fd45538a1a13fc38982b1057a002466585eb0302072a293c005060a1f3a242c44b079a0cdc002830506b61ac4784817d02e6059c7a38e951d9e0fb47c783ef1bb207746bf87b720e6366c70e444b86aa0d5e1ab842b0c9a3f84182833706b63e521b0c307060a0e2466543578c9610aa19bc005060e0cdc76a81671e210cde18383371d3600140868f4d1e2206047d381071cce388c75590051b350cde183800502e63c4219acf1d06ae3c220f9c307060a38cc02d41d7876a23f2095c12b1f020d6c7de412b86c20d5c7c54005866e0c14183800503e60cd41828307000a07cc27f850706aa166c2d084850a4e076c37b81d70e72112c0b4812a88c72c04440412b8256001418383050b663c22225c12b000a0c1c18284631f5a3eac76a86692056093c2aa844a88c70d747c98f911d9e154c334902b049e112e97c87ba83af0c14183800503e613fc28383550b36149c0eb843f0ecd075e1828307000a07cc27f850706aa166c29386f703b6168424281d702561d9c38d85d708960d747d68fab0cd217a474d81751e21112e0958305060e00140f98337081a3dcc7c98f910cd217a474a81630b463b3c115824f10a224ac2698463097220c408a844a8bd300d4236852904521ebc43186868baf0c14183800503e613fc28383550b36149c37b81db0b42121409582470bae3e442f488171d2917a61828f9102c6168c1158e1c8baf091c1828307000a07cc27f850706aa166c29386f703b61684242812b006e0d747d68fab0f1e3a6c0b18ed5106e388a2d9c35d1e21168e7c9887b1d9d168627f8305060e00140f9850706aa168a0ebc4ff060a0c1c00281f30a0e0d542cd81d70b4212160958005060e0c147a6835d1e8d075e0958305060e00140f983550a0e075c1ae84851f2616cc0b481751d9e3a5481580350f6e41cc2368f9103b61fba2d9c12b000a075c1ae8581860a3c22242c00509fe141c182830703e60d542c041d789fe0c14183800503e6141c1aa859b001a0c14183800503e6141c1aa812b03ae1fec7d541d7860e04ac7d68005060a3dcc01b81f31e2205a40ba8ed51d361f4c815412b860a0c1c00281f306aa143428384ff06ce0dcc242859b0b6634240eb800d03b63df47bd85d70fea07dc21f86fd0bd204ac7bb45d78cd20dcc1b38307060a121c24488511d96058c74880350a5211b411492228b670c14183800503e60d5427f8507090a168e2cd85a18e02075a242c305060e001419b81f3066b194c0eb41f383e60d9c1be83731ee9001619b80050a4e194c24283348a4f0c1418381d6890b0c1c18287eb06b20d94697443f8d3a121219bc6310fb90cd618383050bad00161aa8507060e0c1400283350e521fec6a74335860e0c14002850706aa1e6c1ac83710ff634ea095c50d0a0e13fc288899512c616d44ce40058f36143428384ff060e1444002845b02560d6424381f7132a)) (q (ReplayFast.packedGroup 6 0x1d603b815300ba01a40a48bed00ea055e0048c5519ee337c28f9105006a0f844204149821601a202ec07719ee054c66f854700d20df41bb8bed19920fa41c783eb19e233ac602868902d620e4636900303ba01740a44153800a01a438c87170a62375c28a8e0506a6005c7f8808102a61ed4212818319920de45f64153894e1bfc7fe408180d20a5c4a8407780d209ec03b8cdf04720a2c225407780d201dc0868bec80ef01a466a8d631876002462a803506fa01540438e7d1082147c0f3807598da059464140698012315464c83f117da01a403a807719be147c0408153197e358c66a8c3b06fa015422791311cfa31b44208de30aee063c2a281eb19e1054e0048e9918a9020603b870b00ee337c03a83f117da002462a80811d3232fc0a98121037e311c66a8535031e07ac105837d19d633c43158b9682a700240c5408180ee337c64c800918aa0fc45f682b1057633d411e8229166e0df466a40779932002462a83f117da0ac415d8cd500ee33dc0408cf5047a1c1c1148669166e246c43d824906ce31b46568cbf0a6206fa040c00500ee33dc1f88bed19aa002462a80350e321c5c29780810a2a092c2af8cbf21f631b2040c07719ee0fc45f68c99001231540908c6d10f6089c6104077800a01d464c800918aa1c6438b82b10576156c225858f0de6003428a8cf5047a08a4488407587e22fb40408cdf00ea048403b8cbf037e002462a8c99006a091c3c78cf50a7632b41ba8e2708b60adc38987150576040461d8273089e1b643c48cd5173e2e7442590670502123c067c4bd1641020603a812100ee32fc0df8c99001231541f88bed006a14bc2988cf5195a11b43d887f31eba335203bc07500ee337c0b48c8280ef002462a83f11d322fb203ac247001231541f88bed056e0aec636827104de358c0404069801231541f88bed056e0aec034824700ea31b41378077010332fc6e880cf0f7901d60a9806999320fc45f687190e2e12b4258806900f201d465f8c3b010233dc240825108ca2d2c0ab83c906d2375c2988cde810301e465f8bed0012315438c87170e2a15a46eb86e70b1e3a6466f4069800a014400f8c990e3212cc25684a718da020467b8485197e01dc0348dad187633542c7870d0a76093466f8e9f195912160408cf718da326438c84b3095a1c541998557090a1ef46bf909103aa30ec0378c0503ba320c67885610c4e191c2014485801231541f88bed019f39f438f8cd4810332640048c5507e22fb401a8c6d00a2376c3de87fd1cfa093c0408485019e32fa242cbed1b8e3352067cc6d057a0adc0398c05019e33241f48cf1040a077452243f187e2320a225c7170e2a48da21fc5610e2e1c5480f86ef08b60cfc1b2800d19bd0fc664c800918aa0fc4225816718da060466f854b19aa0d941b88cbf195a0fa41c78cf119d610fc344444b890a112c0c08cde8897112c64c43f199320fc40c08cdf089612160b38c6c8897002462a851f0a9615dc21fc83b20e6366c61043f58ab613c21f8ccc90302337c1bb8cd487df108457a43ed85720abc11d43b587ae4c1439b43b3800a1b748e643b187620ecc6ba83af1add0ece1d983b51f010ec67df8d7b07623e32002c00511d50f4e34f8240879f10841fb433785be135425e8336879b1fb445a8768878b108427343ab8db20cd212ec21304b90e7626a8fe8870710841b0c2e501d9030e6e580c31e79006626a801886bf12f41f24359857a0d621adc2dd05e90d6600481cc86af0b448244341858a42a219bc2c509290cd614690be86330eac792430b940e10545014173851e05ca184c4e1060f201c41441a985d606a2179c3bf05e50c160388b0285f7176c86841f78bba42020f9c5db2101075e16a85dd0e61072e16a8e4a83531854100417d8bba45f20bdc2d7022d05ce10b82e924f905861628fd282570b243cb8dfc820b0a4c58f405f85ca0fd201dc2df201500ae21084e4804f209c7fb8dfc8043105c57a4005800a1b944654019882e1392002c019004e0d7c095802b00420c1400281811e0d00ae00c802706ca04ac01d830500be00ac32c8f0a80bf00ec329802b86aa001400c8307060a0c2c2158107209e05ca013c30502560c1c02f8f43000a042c14b802b004d017e182812b060e05f47ba817b0076001402f86290c9a190c7bb8f790a3215142b9883b035241cc7658e1902c2366c748405f82f604ac1828307193a00ec1aa805f06aa00ec0958305060e32740bd842b00320c2c08241a9860a04ac183817d1eea152c00281070056397c7288e1882fb04ac0028307060a0604782417b825600ec00c800506aa141c27f8307060a00847b881831e8605f42cd81db02f605bc37b8f7b03e63b2c7be8229049e1f4420d8917073a24c20bec30502560c1c002803b003200840c18f430c7e3de40b781071d96397c70c802b1b3d04ae00c835906d61e44095803b00320dc41ac800506aa141c18383050616041c789865303b611640b9c08303ed04ae00c836b06e20d6401d800506aa0c1c1858181196a3e7c32c842b00be0416082876709ba1c8c05781f6820b006421f84cb257607da02fc42b06120c2c3b4876b09ba132c25a403b800a043400c802b007600640028307060a017c7bf8371020e3ed47378e2d02f605bc5be8bff044e424c1268d9680bf0c1c182835906ca) (ReplayFast.packedGroup 6 0x14ec0ec8cc680c7018c0724157800a1c6438b8389197632e429d8dc482a705241b280090a8a054c6228c110d1240c46cd415382920ddc03a810b024206fc0a58cc70a7603920a5c009057a059c713856b0ade0adc82b9283056e0aec88b86ec829301d4085811d82ce31da03ac12106fa0da41ba8cd1196601d4650410b82422f745f2836506e22f5403a8bd280ab00e42b78069001201540c540a399160df45e8408789aa21dc4408ff510121cfc31784e480cf19e45904055896612b425384b100aa021c10580a300ce4192051c00b00aa021c25686590c8a028a043c069001200e42b7818680ab05e400540398072042c0c080548103322c1148cd080ef32ec1148c8680af015c03b8ae70b6a2baa03bc5bf0b6e2cea02bcb3d15da16e45a340558072002c085806900ae002438b82b10e260aec0b4805517ca08ec0a44055800a2f340048bcb17a21c6438b82b1056e0aec33c8229047a01dc5f386f70ab6015459b891b0a2a14c41884077800a1aec1278271121e01dc59440578072042c005806902d200240408c49010e052c02b8c50810f002461e8c41057a0adc15d837906e60d9c02d8c43188a0fac1f4853100aa092c5fc8205189e09c462981dd049e240202bc009187a015c62084b3095a129c2588641188614c40438e7f1f66054c6294087801230f462082b705760154125827118a6093c49140818072042c005806902d200d408e814b02ae01540b58081192a057c6354081806a055c02a816b05760adc1388009056208f40408c8b18c208a41278b248103157400482bb056208f40408087045221ea0b5cc9318d20f9c6794055856e0aec6b1826f00a9021e634822901c2244462d85310495020601a86551926316402b80810f0e021a040c0050a521c6438b8713207241cc76e8da1190a068c29880810a2a323c4a785b712a5055e01a816b02ae321c62c81a71e2d05ae01a8c8b19a232cc630906108d9055e01a8157197631740afc46d0f561ba20abc03500b21c7c3c3878520e6368c2368f5118d233cc0a9c6f707e9052e01c810b00161954389871524950476085800b0e261c5408e80390216002c03486550e261c543b186550aba076c0b487190e2e129c25886f70b1e092c6eb80171c1a116c0a584571fe1052e0a9814b06e632a4655885118b5052e6688cd310a2318208ec38d0239042e01c810b00d2052c38b8719000a2c5c03b414b8e26002c03487150296162c3b04153991632141b98bd08297001400487190e2e2c5c28a855f0309042e01c80690016002438b82b1056e1c4c15d8107047605bc1378055021603dc0a4c6fb2599042e25884ad08f6002415d82b1047631bc63b82b7057609bc6138c8104a2118459340f7801203dc6208c510456301a07bc87d045208b460640818a5a19242f540778b0a3ee202ec00918a6089c60f40558dee112a01ccc79001201a40058039031600140048c4b17be00d464687190e2e1c4c38a812100ba30c402a8077089e1e1c3c2903920e6368c1c6846d1986336c04081bf0a2a32d42a1833c81030024625853b0a6a328c93a8cd680ef2f7c1d08cc306f2332a02ec1210012312c5ef8035191a046c15882bb00ba358c0df8cdd0a2e332c03b837306f2328c661853b0a6e09fc11e8cdb0e12335c66c822908da19a448e854d0b3e43f203bcc8d1996002462582b1057601dc651853b047a336c3848229166d01de0048c4b20de305a02ec00918962f7c01a8c8d0e2632d402c805d010e1e1c3c2903920e6368c2368cdb00ee328c2958ffb026210f411185f319961bc47a88cdc80ef001409080091896323438c871705621c4c15d853b0476305c28a86b7044e15a421e8cdd06da332a02ec7130e2a0e3402e40398012312c0348c8d020e305c618822702ce00e4631406d80b20d9c756406980160a5c376404d809a0dec1be8cc080bb01b46618bdf06c632d2005c00b19be01a40bf8c828017017465f800918aa147c66a8365001633dc032c45d0671002e02e8cbf19aa0d94034871500ee07f463684f109f2002c282824704c613b41e0400b80ba32fc0328cf119aa0d940048c550a9201a425684b108b611e46e7810b001600d45f6407786ca15240048c550a3e1bd42bb8cf5107641cc3048c2080cb017465f8cd506ca15240348717095a1c54258806518da159403b8ddf04c205ac37a86ef17da33d422d910b1dca216a03bc0050e2e1c6402e8cbf19aa01946368dc50aca04841b2856f095a12c467b847708ba2e4438186910a762e346568443184101961b2800918aa147c032807719ee44147728f5080ef01940048c5506ca152428f81e7029620e41238da3087d002e0048c550e321c4c3fc87fd20e621040058575034618a431585eb19d501d629d81be80bb335403b8cf7095a0adc15d84b100ba32b403a8c3b08f611847138c6d04f209545a5837106e6337c6738bec80eb0174656806900ea0dcc0af4075800a01dc67b805d00ea337c2ae87190e2e03dc040851481ef32b425384b10a5e33d422984410b1e2e3a03accad0a8e0574610405d80ee01742b5855d19be01d407b837d020e2fb207bc07700ba15ac2ae807518da055c0a48bec80eb33dc66f8c6d1876118412a80f71841017603b8cf70012315425684b102a6337c28f805d220a20e48018075187611ec75e8e2718d9))) (q (q (ReplayFast.packedGroup 6 0x48920aac0051e4d054e00281fe829700148714149800a188a0a3c005239904be002925a825b001477a411d800a4622085c005246503de002925c81cb00147f540e1800a412a068c005238d028e00291ca811300148344081800a173203bc0050a1501d6002860a80d300148c84065800a1f92031c00521c1017600289de80af001486f4055800a0662026c0051b11010600287788073001428a402d800a00b201ac4db0da21d3a005c20b0ecd0006034800b00aa048400081bf0a76002415d82b1047a00d452f8121037e14ec07b40018082002c01a8055024200e42b7806900121c6425984ad094e12c40008e7f0a92015c111804d0ad220b407b404d896212cc00484ad094e39fc02687170e2611dc5c887090a761adc21e8da70919015e02a8041000212c42598009095a129c73f804d00d200d415882bb00ae1aec23b823b1665015e00280550082000425884b3001212b42538e7f009a00e401a81210e321c5c62985690a2a145c19c404d8012116c22e845f18a603446114001800a01a401c8055001600d409080090e321c5c15884ad0e2a0aec258851f000214ec28a823b0a8615a42bb8477107641cc0268b39166604c40aa803d164a1b0460f404d800a00e428f806900aa00d438b87190242002c000853b0a2a15a4020804d00ca321c1138c10809b017464a4001800a00e428f806900aa010400580350242050c2b780090e321c5c15884ad0e2a0aec258823d000214dc28a85430ad215dc23b870910722e445cf8b371b46135c0aa807707aa2d3c22e82e304b9000600482bb056201a411e80390a3e015402080350ade01346478cb719c615247108229107620e459b90731b461c2409883d5000230cc19f845b01a1013603480f700120aec1588069047a00e428f8055006a15bc59b87090d7601340968ae520e60d64106883b02e23884197404d8e2a00d459c8b351656135416f928f2029010601a803900d200246248c8b0a3e01046598e21107641cc6cd8c14808300246248069001600d402a812105620aec0df853b047a020452f400b806a0154090803900d2002c00480571892328403a81bf00821e1c41d80631ac630bc227804c80c70024624851f220a334a020c0091892010428f8713207241cc22891070262018c040407580123124020851f0e2e1c4c659908d1c42088c040883b207241cc28e8451220e10f435b80638a6a33346ce85b90b7e31dc0728cc080af00d402a803900d2002c02b80630a3e01d46428c9d1c4220ec8398d9b181d01d603a8c870a92057460640758a3e1c5c25687150962038403a80a3227632ec04480410a3e1c5c389903920e614742289107026210f411186b70a6a32dc6ce85b90b7e31cc65880e58cb22e62051c51f0e2e12b438984b117aa2f948468e21044620ec81c90730a3a1144883843d0d6e17cc29a86f117c211dc5f385bf08ba2e4a044c83b220a32f43788dde80eb41bc0b38c0a80c7002425984ad094e12c46218e7f22762f2c0b38c3e80af00d402a80390012015c6218c3f0012389c22d8121037e145c0b38bcb006e018c2bd883b107e210481c90671cfa0c5424786f90112014c20b90f517f1018e004862902e2313c2a2862b070e313429a8c5080af015409081bf006a00e4034800b0e261c5402b816700c601d431481710146329c317838d193d028e28b804101c2028c88387b120e639f441d8d99220a15145f18cef046e358c61a40a38c52145c38981a3014614d42f78ced075215148149126814712cc253871301460fac1ec80e519c218bc66240e58b6e42ba051c4b3095a1c4c38a838d080d01d609081bf00c6145c2b787130af620ec420903920e639f46cd80751732303c0208315220e0ea42df81a30bde306203ac167024206fc28b80791c4e15ac004864f0a82082c82a807517a6113c0808c2a80eb0adc38982bb00821474098843d0446445c2f940638a2e3214020806300ea193c32c8645191e322464883af0a8a15c203ac04100c6145c3898b9902e232442a283871cd215c4649883b0a6a41cc64785bf220d018e3148171192215143158387191e14d4649405780d231bc01c856f00d200240c7803900aa04840df85171c4e00d4034800b0e261c5402b8c71008201d40989073107615ec3148c7f00c61a8c3b14075807200d40348055024206fc02b8c7120de389c0058223183a018e02085170e261c5403185f3087a0c5c81c883b0af618a43b040638de212c4256912880af002415884a7057612c433c822901c208f42298313166100d602a8039006a015c1be837117a6059c638405799420dd4026c11d17b900d600580690072015403a80630242015c05181bf0a6e333408e8009189201345ee83e9006a333c236854520621a22051ccb30ade04740a3405786fa0d9402b8bd502ce31ca02bc37706fa015c051804d02ce31d2051c3e917c6059c63e4057824206fc29b837d00ae2f840b38c7a80af15141bb837d00ea018c33c800905760ac411e851b0e26028c0268bcb04521a2441d9073025e04b45e281a3179e0f2c32c80568147059c0a58c7480eb028c0b38c6e80c704840318c8b02ee324c1b881bf0a763212031c075021604840a4836506ee0dc4031815301ca055c0df838b0711055e29d85351949039666383851951018e1b8837706ca04840ab81bf00c6) (ReplayFast.packedGroup 6 0x22ec0f488d283bb23b446182c503b903b600f80ed065e0004145809711ce166475340ed803e0b4c26583c9091e0b643b388c303b246e407688ab114e227c2da84ac81db0b4c07684cb8e2a0ba480d43c9841a007a197c2d32035037e20b8b48803f230c24788ed1162224c8da88b7041e237428985010a1e142406f81c705ba1f847fa832f119a135439f84250bea0f2400f44b3882e225a197c48f1126230c47685130a02143c28480df041e22c447991b5065d12c63098844865f184c26e8edb1199007e1cf8509003e20f404b832e82d710840584025897a39046fe4017802e048c00f8125023e0094167816b047a0b6456f44ad914612ae25e826e891f00a4449448d817a05ea242c13724c1120621884d9069a13ca23fc167231506362658736808b1654105818d008a061a236c84910c1119606e8ce4815f10cc05744618b1e4b3a22fc707001a1c3222ec69d22a90996104901883f30b5c0fc4037806e0992225c4db0895114e3ae9203051e1b4c303860d02ce1c1a177c3bf25190a2616082ee82a70b9c0a9414b8512052a1d7c4c5075d060e2668182889f14bc2f8444b82024bd21f3c6d307cd0abe3ad82ae867b131c19e431185d60c42202c2d10aa10d66265884685630ac41ac41ad858e06b2177c2db05dd054e950815282970b9c0a5412d89b204b21f1c2dd0cfd05de08e817684af0b0412b415d85d20572070c50901c10f66165918e81a30a2406841df852a077a1dac28f25c903de17480f687371d64897438b8eb61dba1b3c69d05ae1e848cf845909ea05ea19cc19720b90bce17984e284231c4c984418185d60afa0bec44f131d044616a817c805300a419c40c389aa3a0a014c2d90186237446181110302047c16a817d089600a447188f3119a135425d8af522e20b0441788bb042206ba061c11103020b6401482ed0186237446188f3119a22ec26a84bb062b105c1c540ed889622dc47188f3119a12ec07641ed8976071616083ee81870a1c0d7402982220b543898123024a0afc267818103da43442ee88e706ce05ec0ec844b05d64bf409081c5062a3ca401480c3116d0e2e1608af4805300a4289874d0e960f8c1f4838b09690c560838109162d07b63ac88e683030b54091811f0bce02ec0e94111830207f400b802502f602f4088876f0672044c00f8645062a07b406543158bb61094766876f0ebe0e7c2848501003e144c41e8405075e11fc1da81ef8022034a0c0c017004a05ec05e839f0672044c088801f005207f418a820f03de07b4175839b030205fc1ec83d123022bfa1ecc7350e6e1bec3b4439b91ba238c00b80250672083c17581ed03de0b6405e84210736230c17a829907b209ec229439b873e02a42848121003e047c01287e70f2a036403e818b052e1da48688ef907a20e6c41e4455858612e444b4453824a047c84a445185be0b74486444fa27225f2226c42101d9112e20b842112c90cfe147833e84f3048409286e3020209e215dc2dd16250a1614282ba887f1b04674436d852e0db2203c27d07eb0b148e1872087e3120c24a43eb8f060b821f3c121024a0ba498343e185b622fa1edc4bd09c50f6616082c311f10f5626a873e83fb07f41e4c29711cd0e3e2108b48871711f421d4255897a1aba126c2dd092907f60fe88e684732bcc94641fda5ce07f437d86f70b32165458b807d0242047c083824104ea079c11c890f124223ec44d838b125e0b1c1268759127e0b7c26a82f507de1f9c25b879501b20b5c8fa424d91f6143c280811f0bd60e3c79b8e8904523bfa0fed2e70b322c5c08381fc8473048413a81e7126501867818121023e39647618e8b1c2601841268227007a21ac3c78f410de63cfa0fec12103fa1bcc7818e591e6a3b0c7a08e1308c2423a0fec11f04821c1c08f8239001a24446e68e8a83cf0f240fe81e71c9d07f612a81fd1d710f2678081fd1cad0f0616585b7083611521d7c42923a50e8639f862d09c90e3e49d85b712650e2e491841d125d0e2613e8298870f0b7c479438587d211f21b6c59525cd0d9e2878501225e266416a85ec86cb025c9174363929209f449f433f8202421219ec69d1ff905f6104817c86731c4c16b901a862b1c4c16b831520350cbe090811f030a062c2cb820e863f1da481d43178dc6361218ac2e7041d0abe2e483150eaa1284255903b055e16b218ac2ab056a40ec25285ac80ff028c03f43138dbe08da188c6150ead0af63558ffc8577053433342838506273c4e985b513a90ade26c83432265067e0cf888882f7133c0bd42a7890e0a0620e84e684ff14bc81e427389a60662138c6df0db600e2137c2c5241506ce16b84cf0365098e1cf82d7099e179c40d80bb237e0a6c1ef426189aa12e43be8dfc84bb0d0c041424f8da21a3c0ff82368497120c21784e1022a1132063c1970166031c8564249860e0eda11bc4db0e9d08ae26790d121a606fc3a441ff8c3e186401c41fd84a2093476041e79cae093c72441dd9126238c4668ff911d9076600388a2812b0254047802c837f0b54985866d2076174401c41a78ac240ec2d28040833312e42714183863e02e41ed409d80960f5c198853b0e6d0016002809c82f300147af4177800a3d2a0b8c005206905be00282a682d700142ff4169800a21e20b3c0050d21057e00292fa82bb001497b4157800a)) (q (ReplayFast.packedGroup 6 0x8e446c84bd058a233c152875d11ca0f14413882f1fee1e0c9878533038e0bd42d788b311720b6c16980bb0b5240640f5833f11810a9610182eb1172071c3f490c510120f14472423992c2260c06989150e2a08e489c8970853f23641c3829f218a265a14fc387082e139c4178783038e239408ac6d109b60c4445c409981321d6447a4099822a0b5c17e830321a2434c8978679053e26844b5897f0972176c22489ab0132209c4d083c5115d0a7e46c90d304c70a948684115853e0b5c17e830104c61d644d089ab0976105408a897f0f4216bc17d83b6822b12ec17e830306020bec1db85af03f219e4224811509cd0bee402874284c70a7c16b90d121a644bc2d7867904c60a9446c42638752098c17e8303060226844bf89ab0892105432b8810854b14d40af429f87520bf41818301210211748aa80650ebe16bc04e82630cf20a942248811100e0edc14f898304a22682152c96d04a225fa14fc40d081e0a7c8ab8990853f09441a4895484a3183401a417391be05cc467889509a6094420b84bb05fa0c04184817a84c7098c4b884bf12c1098e25c84bb12b105ce0b9825191de237c26984bd0e1e0c0c18088c5058a3c941518494847313041ca417391be23140b9823909a6239416b82fd06060bec940875f0cf225dc25c81c309c508e61b388e882e7134c16b84cd06060bfc0b98367022e02a44548421079e139c13d88251052204c3ca8469178603620b9c23909a605cc181830105460a947928199897223520b9c4d305fa0c0c0b988af115222843ac84b90332434c413867916e505ce269830305fe0c0421083cf09ce209441788130f06119c23482f501e2094414f829d05821f6c25c8977125225fc0b9891284730b7c2698239084222a41b382631142226425c82c3092908e616f823904c60b7c273882f0f064a344594239a3720d9c11c88fe87470c0c18084e30746209414f829d0fb50e8e181830105e60a8c1528f2487431d9c003409d85ae133c04e817a861302a418483b8872b0bf41818dfd0d06203a1b6c2fd06020b14261836c870f0b14261837585fa0c0420c836d8b6a3f248544369842e0a1c85843638f4648ea146c6d11c69078e387830306020fac24f41b7829a0a3417381b703c608121aec20d026e162c0c741b9837202f21a8c197055a08740e68265009200b2197c32f1f2e0d747da432f86ea0da47bf431b873e0b5c1ac81b3098e1c4c25a80af0242067c21a803901ca0e8c91e8351005909e6104807515c109c62ee875b21a1005e24084c90686005a127c481099210c471a8017800241f41d2801684570c04181876c80530c6c26288e100523a3421a843300ba02d404a839480e701cc70641ff89aa2afa0fec4e509aa2b6a0f4c4bb0031079e159901c83bb1fa440487e11fea0b7c26a84bd074212aa0ecc2c5112d06fe42a88571fea3fdc93841afa44e07e200fc5b5003d069e1168131a44604c20c4c5350b4e00e200bc01708fd061e00b845280ff005c03f4095802e02520bfc01703fd05de00b827082e3005c0d34169802e06fa0b3c0170455057e00b824e82bb005c1d94005802e00120abc01702ed055600b81708297005c0b44149802e059a0a3c01702bd04be00b815c825b005c0ab4125802e0552091c0170295048600b8148823f005c0a3411d802e04ba08cc0170259042e00b811c81ef005c08540ed802e03da072c01701c9034600b80d08147005c0514089802e0222040c017010101de00b807680eb005c03a4069802e01a2032c01700c9018e00b806280bb005c02e4057802e015a026c0170099010600b80408073005c01c402d802e00b2030d05f0e6500a61d784af2555005e00b8513023e03b4014806102120a44247844f1e7e384c7458e591e6a111401e846480c3048408f8017030a041c01480ed00c2005c0fe81af005205fc48d40ed802e048408f930125cd00a600b81fd05a6005c0fe8123024a00a480d82110e2a1bb407687668053005c08f81fd07fe048416c8029021a0a5c0c48649091e1daa014c5af002e14242808121023e061c0c28649020e1b5c37b827503ce24bc44d8029023105fe00b811f1e06122c709417d8582225a08cc921095624ea076c01706d9007e261826e802f005c105848f11da230c46e801703aa007c38a82eb065e238c44984bd11622c4c0b583e109a60f9c13c8988803f0e1c47982c505ea1f847fa84bd04de1abc290811909aa225c39f8ae30b3e18b42a68669112220ca00bc01701da0f24247801f124224fc49d89011266071c3f0892f1fea0e7200fc48f0792005c076801f0ece07640ee817f11da114409284bd058a12ac35782f50cf21f847918ff502fa135457188970e7e1aec3168707134905f622882c505ea1f8c7fb84bd121a22b44d4891f21520fbc1b181e912d2134c64c817c82ff005c1e4848f0ece07640ee845104f605fc14c87e10fc63fd47fb84ad21d2325c33c844d052e26b2226c2c5097a135457188970e7e1aec3168703134907761e48017129207744a2889d12060b9425e844c895b242c4d8839d134d07762478946802f0f2438a801f091e0cbc16c8017052e46e43b581d9112623b446188e303ba233416284ab0c561e7a00bc01f0e2a0cbc16c80ed0792123c46e889311da22dc46188e3117e10845a484bd0d5e235c00b86792316) (q (ReplayFast.packedGroup 6 0xa54588920702f514160d48ac50a030b5c1cd801489ff1d6433681692616047c36788f089f702dc0bd43e7899e1d641f344f782fe450a279c2c3084212ec05585b909ee45c424c83bd10161e0c3e384f289ef0b0c413882f0f821e0c279c48b05424a32245c0ab0b7206c2230c5e30ba200e2227d1730c2a0bac2ca875d236e1d4436480808893053c04692fe878f165414b92ea84cf099c33992a486a716540f7c75d22ae36ec30986c9010219720d4cac702c72b0425e83c713862a2c162816303ea127c57a84ab04aa103420b841d03520d4c6c085af03de1d94105866083df13348a280b51d9a012c33c81ef0cf213dc8cf8a9a86a70ce455441a9893e0b1425e81f507de2b0a0b1ca8b078e112430a81630352113c9018ac4835306a4255431d8eba49ea0d4c5af0c2a361426e85c11b022c8c26692b9073e109437080a31d9a0324200831d06a5058e30a82eb0e2a065c10482d32042058c968844e82c7065c10481a9017e1854175902105a60b144e184ab05ea16bc3f38265039a1e5405480d502c64672224ca8b078e112423084bd15862c4c51b444995160f1c2248461a04a113a224c4f315150f1e5608a8b138612f416284fb0916095425582f50cf216bc3f48809078e11240fa8af509c6103420b841d155213348a28ecd016a02e454d802909ee2c3c0f7c295048245dc0bc853f043602342ca810b03de196a224c48b095612f422443c793860b1424584bd034613fc562846103ea2bd42ef83c688c31d7424584ab0b5e09543ce8dbb011213dc14b846089ff122c25585af2182095227dca8b058a13ec24582f50fc63fdc5618533146d13ee545848b09e746e427944f794ca1a0c55a44f39586007c55444f19c4a21b2276c715073e361426e90a7096913a61758304899712f42729037103d13161069302897f04cc86b818a895b16e41f141bb8e2e06ea24fc2df159102662d783e2801f0264007448f8132411a246c09909ed122e16e8a4e87b3064c1ec447f8bea450a21dc671102a10ea236cee9086a0392234c5d3017a379473541ad9fee1c3c9878dab092e06b219cc20906710f1e04c8417097a2c6c5d4895d05ba071c26a8b2109561f842908ff50e7e1cf42fe85fb078e19a427444658b5e469c06a44538b2a1eca228c2c90701113e16d8a78889b1714236868a87c31d741f0444989ba16bc52782dd146e3604589839f15861334309842525dd0d46040835088531b240ab40f789ba1d4c36480f685f30a545d041bf85be0be47f44087837e021c31a43ff85ba2bd2100c07504010f9e8ab816887c336ec30986c922ae02040ab85890cb50f5e34182548793015485642e98d7648c20eec1dd05c102ee17486e301750ede298817e8767131c026872e8747087c8884395a4a6456c34f829500c61b543834387852a1a942ca870c86eb1b54365803886db19e411f4309873e363217fc43724110abe30382ae85fb178c39b422b86860e7c211923883c7028401640bb89ba02ea0d2cff506c50666054817a822b14ec1cb40998132237a067c42309f5026604c8115061204540cc8099022a033c46a84891191033e4748343022a078c06788ef05fa06940f1889504561084472422b89aa1c4417f8caf04550bf626a871105fa0bfc20683430846027464d822a834b07cc2c982bd013a06921b1c3430e7e1cf42fa86bb06c5078e0f188f4869307cc2c98427013a0e420f1c0cf022a078c47741678eb200d4868856305ae1d6401a812500ca16940b3422b89ca08ac41342a585ae0a6c152817a860703fc1244301811e0922151c713099e0e7c25a8439069e09260bd81eb816a02e401641e3802a23a20b8c74102e10626297852d03f1057e1a78082802b137426787130eb2052c86990d122ae05a4347869b0312057c25a843b004600542464115819e23a408a88ef05ae1e842d7839b08ba26ac34e8367231625ac0fa81e2822b23a4067811511dd078e17e8301097610541249170822b0d9c0bd88950152135446782fd060212ec20b83b9060e1392067c0cf0132045425e88f5118a225416281e311b2134c24388e9119207ac90f86791bc2467c25488cf082e0dd427288e5105e1d743c190bd038e22e20f5c2c5097a1c3c181830110ee220c3ed878305460bd20f1c4c9231610c4225867911820fd413e88e922ba22f208ac4bd03c623d446288cf061223540f5848911ca232447485930da204543ae870305ba2b7a0f1c8f50612235424488c911d205ce368839f051a0d0c211923b086e11f40838b95063a05fa014c4290051033e0b984d5097a02641848349090e078c151829d11d2232444a88c5019e0fbc33c88e5233e164c46784170289078e0f188c4869305cc46c430991b2120c46a417381320c2444a88c509aa12f417e82ff05be0b141f781e311aa239424488c911d2164c0a2840d082e233c26c8343073e48ec64d92c502e5078e26a84bd03c50c268c58679019e231217dd2c5072205ce18e810a8133026446f8173066e23120b9c8c511be02640b982fb11b223bc46a833d11d10bee16f84d50e220c0c18084b907463c9446c88ef112a09ec14e83ef11ca23a415ec75f00ca1b5492a42a587ae07e204cc09911d10a7e30683128473133c15e40bb8ea61d5c309876a813305cc04c88f5118a23bc05d889483d710541b640bb853e) (ReplayFast.packedGroup 6 0x138413f926b0a760d3c206842700460cbc54242618ed60a447b2403b826608347f94017965e2e143418b7a802300444e6801700760cf400b803b01d210c426787130a6241f41d283a7009a0d3428780828077005c267801105a6127401d8079218e154475b850480f3133c36a826102d100ee00b849d03ee46e404e8011141a153c01d86bb00f2136486382f302020f0c112847b06860d3c21b842b09c211841d889be85e70b7c26a89b713720b0413e82f280f3005c283849c804b0a1c3734017a372004400b855500f2285c505840f0a2627b45138a1d0912068401240798aaa005c24e80112372148c2898b8b00f228544f58a09081e05f203cc2d307ea1b6408083c3067e146403c90c70a09148e26a8555002e00448dc8b8b140227d44f289f70592103c27288271fee148c8d687208aab00444e68011139612740088017232a153c2a883368a93286c50a8a09061e12242a44551937a12244e04549881e3e0200bc49d05a6005c00889cd093a00448dc8549139615445c589bb07eb27044dc83f5136d154e4e08dfd136d1526008854f0a921aec571888b0f060b844e5454f802226ea2a4ceb70af2146a295c7090e0e164c3b3452393f228046fe89e489a3134413b451b85a6341428245198946421a289c27701d213467db918a893b00444e4449ba2de37f21f5c5830b1a00e2130c6cb0de20062011c4e70f32036200cc46103f100460118011152a127452c82dd15b60a542838add1fda0952008c023239e004425d84bd0a4e08e455840118046473c0088431099203a44ed85191f310046011826109aa473c5438019104a3fd4548829524a60be424e8a4705ca0e7439e8a8f0d76055c2be834d0e1611f4083801084c30b7c26a8023239e098414a850724a60be424e83eb03d245ac2728aa71562292c24484210936071a1f5c8251fea0fac57186bb05be135452b8abd15620e7420b8ad5093e055c55183290afa1224187870b1f020e34784449d9a0a081a24dca97155a1f841ebcff5093d081e0cb820684c3473c154882f0f060f5c1708ad8840f081c8098261027a15221ebd1cf055220947fa8ae30d7634140bd80b3016e143c01683ab869e11f2154c1e9155d0986148820702660234864402385a6098401184b70a3646e4291402385a6147c1308023152907861a186c6832302a48c64023a372098453782c1157e2b6c559841707560f5c52c852b05ba0ffc04e82f509a2126c24e87e30fd220242738489154a0d0c1e192c515060bb410982a903220844110802301f607821d5cab305822afc1698197018e0eac38d86830a56101c56b8a8304121b6414783c305ce1cec88c81bb069a0d421d5c0c71566105c55f851d15ba02741d584fb0a1d0eae06382c103c20bd416d83ab1505078626787e70fd21dfc40484e709122a9412e834303c210e436a809502d206bc1cb43358db2040419a426185a6098425b85130a3710c428d82768a27098428991b907b9147e21882770992146e8dc80e9231614ec08b832d0a3302cc287825c84c346e4130851305be1354557831514d5144e1698513002f132407481170166143c21880170105143e07f850e8a27144c8dc85268a2746e41308513018e14645308a63082e00644128ff515c61aec0f08a5f09120c3c19b8a6d03ee02742158f8083c3431c1698eb71c6a00b425181e08a330b7c26a82c107de146428d84170a3d144e289826105be13541eb81c51485144e0ea838307ad09861308a908a0b045c270c0b30a0912ce2ee826484c3297413091b923162a1c19e867909760064549882705923d6a130ca890a262a1420e848904c212cc5498629054a46e42704513a3722a2425c84d5150e144c20b801909662a4c41283611fea291c2a782e314e215461a183c28a9f1cf435d8eb70a97431c063850502f5148e25c8522843b08741084549816600b22a1c08102ae16247a74541977612245cd453780fa0042298d0d303f217743b443eb87d620ba296c2c114d914ae54a862915ba1d9c00f8ff905b615bc1da8a828a4f12e425d8aa68a4712ec5d3451f82fa29a40eb8a6c87af0f5c259851b082e12ec28e8897058229a40fb8a6c8a3b2b740fb8ad68a372ac40fb8aac89672a3c0fb8a9287af12f4259851b152a296455f82dd07ad146e289851985be135416484bd15ea2c8420b85158d062a9a259ca5d14c229bc16284b28a2712f45448a871bfa40dc00c43f584fa1a0c1fa45118d0629aa270ca87150a10ac270431189b60c4436d86df010212140ab450f81f600b2286ca13082a288a285c095072d13862449242814b029407f914082cf1b440b3847c893f109c1b143bb87da3ce41204279814644fa0ebc75f0bba075c336868f04f1026604c8ac0860f19b404441ed8976122418784e103530c1c1dd4099813207b40d481f3158902665458099093e270c55484bb082e234451b449f83da06a40fb8ac481332a2c0f6850b0352270c04c89a317522bec0fa849f09760b0c010409995522b2451b8a4f0eb602ac04c90d08a1706a413881f7177914262ec802c83db07b45604505816e00b20f6cac3158a270c0d4850503da2a2c210850906ce2b2451b8455156914264e181ed151628dc2798aa883db2b0c28291b915162b144e1849f03ea06a42838a6503da2aa20d7c56f0df606ba283c4cf0d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x6021c9c5b9082a0e4c3e29098872712ec40487df21450e4621084630a650a6e25d829a870f2b7440f8a40870b2b5440f8a3a814f16d42dc8a3e80ab0154053405980b21432125c4d304950c1e3ac830686fb0a4457c4371841611221b0c20d078d0d4e106835286ab0a4458f43518ebe0e52139c48304e50cee3ae8386860703ec18140af8e2e02ba198c29507a50cbe16a84b282c71c6c0b1432b801e0262128c75d04a10ca636683a2850b0b9c142424b8972092a131c75904c50c9616a85dd0e6d0c4e16e8a4a86230b7452a42ff85ba0b7c52c42fd85ba294a0bbc75b055e0b4417e805709461cc42ea806302ee482217ec2d100ae1cca0edc6d903b50466085811885f70b7414942f38f063b6215ac75900690a6e265881f0b7e12646ad42938b7e12aa0ecc4bd03b1050692986a3007101260a0804902f5010e021817a84db13641368dc0843f065c10f408389b2311c1498082832312ec0c8405f8bf2017a149cc471d6109fe38c929e80c31c4c86884cf00c2118210fc159057e087c0ad835084db1c4c263907c84bf040412f426189b24874371924684bf136490e86e30709094e1d28baa849f04cc1dd423787260e6402585910661011e3868391008e0e620dac1b50882110c71b41b59f0e111470d4047808e06d2102cde700df01bc1d5410382b2040c84240a7805a138405341db86ea16ec77541d38b2a0a5c26241d186fa0dc46954191882a0d820c4c0a921b5060626d90bc82eb0b6c16e89d682e30a4c2294165812e159c2ad839882630b7c16d8a8281871084061411b8216450a06dc28f0a5503361cf84250801031621284d90686164c17d822a81830e7c2008e8502fd02b61928396814b0b5434d82fc81371a6c01c400f85a6147c007402f8e2a065c0c04013868648ec5ca83b7073100461698504801f004400789c88023004436884db218a005c01780410026494c17c829502fe49643ab40418da2431c16983c302020292017d1b90855005e36890c705a6005a009d1b900221b4486382d30026005e75b828d002b1384020401380220054862800f0616004c19585490aa2139c4138ff70aa5004e00890c506161b4400b90c3001e0b4c0d1802f016e004c08b85191c0e041c62385511eae3f147718d751bda3514815809b1c8602b200bd0c705a60424060400f8022003c368824f0022003c36882d3218e005c060c47d014b14641a78504802f004400786d1218e0b4c07f84e1002e38d4020c4a3022d005e008800f0da2431c07f84e10202005486190c509b61ce416991b9022e10ac1858b15094604240838477069a311c00b83fd002648b401a875706560b6402081db014a16bc0e8817503a5029605280c1091238bc7c084471f85030654484ab1579029654284ab154501063848679097e010405284890fa902965318a8914ee101c55e4041950a0954551401781fe1384083845b002e0f242874017805e46e416981a3002e4afc09a804f00b60a6c19481cf0a2e36843d4907310ce20ec0208547220a1b0c1be86691a9101067e68e31045a11143348130802f35dc6a580cd1be5003e00884db002e0454007843101d246e423c834309a1003e00b81150022136c0bd825f04a6004400b80a5018a05ec05b80b3015246e404e811504e2133c26d871505a6068c37186db0dbe05c40bb84610082145c0c481f90e8a08dc29e8343069e11ac239841308562bf401680db21660ae40e6800f03221e543f3829909de122459f827d16a9003e02d811b04f6059414c82050fce1e5406a80d900a616746d087a9001e030452a42538022005c05280c502f602cc8dc809d022a136c129825f88f611f421c834f09c1094e8dc811504e2133c38d84db0e720b4c0d186db0dbe05c40bb84610a2e062411b834308560c2c7e08fbf1f7a37bc2cf854504a508de8a08479085610e4285411581fe03ec270817a814b004400b84cf0a3603fc08a834f09fa0292062c5d1018a07e208ac4cf05a6047430f81f908c205c417f40a589b6097c20586db0dbe0e942308154802f004426d82d3002e132407491b904ee462c2688321022e02cc2878ed71e3e38241a5851a802f004426d82d3002e04541888613014a08dc55040a5884e0d0c052423789122aea08ac0110ed634348b38a91022a1dd456c82550a222aea08ac0170ed600448dc813f05a6098413d8237022a38e413d8133163e2be402d8e710a5e14ec7e78f8906e241ba08ac27b08560fa408a423789b608dc13f875484c31dac00891b9027e0b4c130826d05223d82136c42b07d20a4408a42618ed6136c11b875505662d6a02cc42109d5005e00882d3002e09ec02c831104da2a4415a8261105e1e0c52a82dd038e14b417a42b580e20c146dd827f856619aa136c5df00b346e402c813f8842105c55640598ed646e422d8fc708560d0c7d78355012e356402c833b0ffe1e341368e3e822b2c7c57c80971ce214bc08a4017802e04fc2ef8b4104c3139c121c417155d04fe8dc82f2802f04fc2f980171fca1dac1068f30827f004416991cf162a341413082f300e2184c1828dbb06260acc15a82d90db6055c09f8bb7048602a4270867904fe49ac29d834f081a109c0b08023065e2e72179c3cf155a105c1fb42619a0a0044169826100e2184c1828dbb06260acc15a86db02ae04fc5db82430152) (ReplayFast.packedGroup 6 0x46541958aa7174a0cdc24487e107ae2a5a02fc14700060004548805f001e2abc17d8a3c80bf2b6411c852702ee0b74007817b015241ac51e928d07c61fa42d7880903f207f43548697081a0462028ca93001e38044dd402581520c22000c09900060004001802509b21c5403884b10c2636ec066846b23ed0096682839f084a136416784cd252a045c05a81eb2286143c1a7860f0d6611e4028826b086e009201fca35091228c2000c0c500020e7c21284d9059e1334949829500a2045c23881eb04d61aca01ed16b09ce273420e8aa4806b1d7401a400380060262019c4b900bd000e001814700662a3c01e8aad0976003c4e38a3b082e42d4161889715aa4a5c56b403d80060b3c2668d05052a039c08b82b704d607aa019c003028e00cc01f803d052a4654007820f014e057c5d287e10fc63fd47fb839d031b0e1c55940a78bde10ac185872b1e42383c78e8f07014e110c553415f8da20b3c929828d0b56128c257817f022e41ac5d540f589ca45c41fb403d852a1a7c01e82d10a0e0cc426781f90a72045c28185ed20d6382c12940e7852a3414000839f09b20b3c2668051096a045c23781eb01bb0234087403f807e03743b3839f09b20a54682800f041e2e946418f03059e133402887e1096a045c35d86d908de3fd40f58ae3021e396403584911505037636880519a0a0b3c2669295022e02d40f5850f0755012e25e84b9157900ce0018033028d00fe92982d10d3e06342f085cf06ea00e41a6830308f900f63ac91508067003c4dd8a2f0842465454484b907062a5494b8a93072242d42db82cb09122a1c6d983771509000e0a38099001e083c00180330bde1dac79d84611906384c141803d13b609dc02580bd014246f201ecb7515b22a440e382dd0d5e1f8c22287c1146a0f64553403382f602a4569800f152228f42568aae8007051c16780991a0a003c10784cd252a045c05a81eb0a1e01440af876b1c26396406e80f50f4a41ec00180e7087a00fc019803d1e1a347c745808f1e31057e16784cd022e057c4e4840d001e10845478a3b09b20e7c151914305ba3b6435985f50fc202fc1fa415f859e133408b800f041e08ec11c815f157508ee3b485e50555057e94a82cf099a045c05a850f1a0a07ac548823b09122a841cf815f0846025421b80128477139c41782f31479078e55c84211381051e0dc8a42825f051c393812e837306e452a81e3148e0bfc52c84d5058a12f414a89b507de0fcc52941b994aa078c0dc8a4704760cec3ae8035149a293c13988271fee325c20586790b5e36da11dca53148e0b140078a4f09a60e048e78a4a837329540f181b9052a291c52c82ff097a291c5148b1314a60fcc4da41b99452291c0dc875d006a026411d833b149908ee26982c5097a120c1398495104e0b6c7fb82cf148a0db464b41b9897a0b3452980b11626134c16d81b9149d00d614a825122a200d4303814083db103c0f641e383c629542838a5683c7295411d81e284d31a9414a91770436276c8ca861d059e439c1cd92bd06ce13d4281859904d108ee5238a5714520b441cd8239080a296417f8a4f148a4a3c6d741e394aa291c52b8a29149a12e434f9155252e0b344688a5883730da4522401b89b61c5421892ad1a0a13244ed88e1001e006c25a832303c5027e143821705a205ec4ee823b0d1a027c0dc4461801e083c79a445588421152166c9b50842294a110c6750441093e3f682cd052211841274481a06e09ca239cb7f090e2daa1b1c36301311186355919b25790ebe89c92ad000101ce212839f089a0ebc76d80cd00e6197a229c483167d1136307839f015e042c02e832724e50f1e24483c688930b0c93f4237812e08da1d9c2df097a0cdc0ec8483082e0eca1f9c4d5097a1abc25582e103b219e429087e1083a3fd439f8ae30b3e1aec2a686690c0647544268905091d077e14a86a503be08fc3868707043640421d9c2c509a60bd435784ab0fc23fd42908ce90e7e1af42264379818a02621bbc5f5045508be96f8e8682db084c16387e302da1f2c117416d8e1e1f843f1816d1fee4ad21b5c0f925c50abe2db819303590ab615681d1855e074420d42af86d60ddc1bc8d2e855b0fcc6a2407f8bc61a9c0fc40638eb60abc03f806285570b44588831e853f16bc96340ed8eb24b6c1cd869d13320ab415587730b9e022401c87510ab21c0a051c733207614d4076404985ae133c84f804880c70abc3ad83b3009a1754051806282ef1d6c14f817686530b1413e81ad1b85085616f8214826f163c09b818e860f1d64183412f825e066e0cd8bb884c71d6413140ef882203ba183c2eb09fe128485c87530c360c1a131d0a50da61ae414784a90942188430d832900721a6c382872e8407080c368803504c60aac381863b0e61028e0518524888f490440f44418eba429220dcf831f7a0dcc6a3421d832e0b9c10e441385a600ba0d3c529034d102e25e930e80ff13e403f412f8d2a1a9c097407f8c1a01fa1fbc421137d0fd63e48e1482a7185c0a94279855e1d6c13c85d520750fa620a83fe828f07e42f185d1028e1494097419d833a0e521e9ca411db229621e4c679192d0f1e20d84e6878712f458943bb85be2aca1dbc2db14e90ec61628380829312040a443a5882e132a1d1c14d03150e561738dc8843f002410f41818eb6)) (q (ReplayFast.packedGroup 6 0x46600085330e4204643418a6883932b5c2998adc81f303e47b441ab86220bd20ceca6914de0e740a3418d820209820b2c2db02ca0bf2087c28f01fa043a0bcca2b028e0aec536417794be121c5324171904e20bc7fb87830a663b641e98a5701da29520b2cad315aa098c53e416384c629d2016c28f0e760b9c1b5802c82ab12f4269848708be055426f4141882a05f209cc7e9090e2c0206bc0011c520932053c2df05dd021e14590be808f36bc17b838880671da4399903b0a6a09b200dcad5082a2ac2002c41d081e26fa001c43502bd000611180050002134c0238003096e12f400d9115147e2dd402587930c3a0cec5518a93090e037200dc003097212dc0238223000a000422d81b900362dd402582cf022e1a948af90e7177e077c1e58767089a450a00dc3570ebe00cc0bd833104d202a4093801b151100ce1348a348007029c1118047052a001400084d3037200cc94b8087090e120c06b823313b60cec09380a900362a4c0018a8e81af2a244e08a99157a0b74357816b0cf20c7455c40878326138c413882f0f823fdc3c18ed915260b2c1f2881f0cf22a1c12084cd059e4112019c223000a029c02382950002134c22d81b900660b3c06b84e304e61394243840d010e08cc30e89db22f6077c09380a908661d9c00d8171150a05943774087890e021c5448abf15322af416e8ce90d5e164c17440d7904a209c4178ff51fee1e0c76c8a93152a0f946d78679047e29c2019c0a7008e088c0028001037204e40bd91e3066202a4093801b1512120c019408788b6120c1358abf157a04642db85f905ca0b2c04340a7808e088c002800109a606e44d98a2f05ba029c5209297147e0b1424a83ef090628ec19d8a34814f088c00281b9145e26cc0238001070628ec1d991e3147d011e11180050002134c0dc8047014e276c0548a3d15b227245488193097a0b2c439800305ba050457a40a7808e4af42d780050372276c0548a3d07c62a42023c2ab0446001400081b9147a116c58784d309c620bc3c18ed91521006e76c912108910016023800501ae28f4548801b0132134c053804714fe272456c82db236a05ac5a48141955e2b4c20e813b80522a8206ec0e707b6272c1e28ad4803704ec1058047014e10c414884c913b6462c06e8f990d5a1a6400d80750eca198a09dca91014e08f451e8a7f15b22b4c16d83c2800b0a543528233048a483409d89db250e483c00240d7859e0a4406b80091df504e622e8268814f011c3558291048a45b4120920d0566086c10c813b024203940e4409195022b746d78ac680af0b6c540404780ae0a0c04880a7008e04e40a0809902c609cc55e8a77239210fc55f4163812247240a8414180ae0a540488283014e04e40a08151008e012c16780dd02c627348b582850aa1058e0bb87e31fee058c468818c82c7107420b8285152d054609882ee8273011c05380570506024451f8a35136628b409c809904e620947fa8daf2392290209cc295028229042ca80dd15d20512023c0a700ae0a0c02580910272011c04c84d301ce09cc0f184e481cf209c4178ff70f064a3416d80e71501011e02b80910506029c09c804b052a494c0a080dd0ece011c0bb87e30fd23fdc40484e509aa063209cca3f136628b451d842105b607745a48a41028228da053c0570506029c5178a89152626ec14a82cf06e2165410591c9027243641d28a87099a045c05a81eb02f2341433c8a8b09020d7a053c057050628bc54989bb151e05ac269820102c5015e02b804b15220b3c148827714fe0b6c0538a3d05de2c3c4b38098814f015c14880dd0471015e155871301ae029c04c84d3161e2a442718825105e3fd43c18057134629fc6d781771481035e14882cf042e08c40ce9033252200b202bc82f0f06209c3e080a7161e0a440bd80a9099e2a4451e82c323f629f44dc84f302ee4a342108a7505d60a8486d92c3035602fc2d7812703f218f41f6869700ae035c0a840a7952208f41518181014e0a4406e40a7947a2abc0bb83bf014d0aae25c8aba85470a4454880dd054508de206830b068608da151ca3d15a627242798aae851b1d7485e42858b26185c26c80c5084e0d0c2349006827304e49744091859e085c1738091047d011e20685ef06160d0c2e083eb008d037668282cf252a133408b80b503d6143c06e4283852a133c0bd869f066247a45889299241e483429c800584360acc09080e52582001213bc2170cd60a12135cab909062b0a11ec2e70479050614a92530da216a4310861b023e0504959870884a30944547425382620bd2128ca85018a2a1a11ec14d0ef508ee0148aa284732abc56c8a91147a08ae8da89c884034364175830522cd055633c8b0c81af188430d811f00ae035c0aa41fd841608020e1c4b904e610bc0e141f189a602620bbc1312519033e1cf80ce829f0adc0f8822a8247085c1ca8009047902467d0812280f7053c048807a82bf1c5426e840882332ae42998a3481cf29f42998a2c80672a3c54480331529029e25d81fd082e2722038c39f084a13640669143069a01748a2405f910a14ca028c49f152d00d656a89cb07062b72001c19309e214ca000c0990002000c0a3805f00a201c41a88035001e2e943f187e91fee202443881e9070d0146038835100a101c601a8ab309aa0d445588a8705ba) (ReplayFast.packedGroup 6 0x2240768a3f000228ac4178783038e0e245148a2d030e4092044c00b147a022402f803f00160d9c0008e29148228fc26a82df097a13941f7841d147602be0148a308113002c51e803f00160d9c417878314820b8451f403f801600fc0448a3504e6026451e8173218a28c41e38a3a811320bc3c188271fee00045158a35058237f41ad8a3f145247cc51e403f80be002c0448001145628d452082c1097209cc26a82df22d60fbc04c803f147a031451d408980be002c4138ff7000228ac51a8a41147a0b0425c8dfd09aa0b7c1f78a3f03e628ea02fc00b1365012e26e80af073e0b5c0bd831b06b213da019c2d70715009e0138272804b184423e82a5069e07ac1ef400b899a0004019800b004a057c4e4804b084a12c430980bf00be026405d84370e8e01c202fc4cd09a601cc56c805f083a038202fc4bd09ca209c4148ff70f2a1194205404b800200cc005802505861dac715820f00be02641d7804b0be63cfc56c81190a22220c1798a4c80bf0004019800b004a1dac71589c909a6035c06d8ad902d60bf45a440258eca2724012805f075e012c2f98139083a2aec56c85111642095479f8aa5029e0bfa02fc9c90132017c20e80e100e7085c139405f827212f456c4025939200941d7804b00be04e2012c1f5004a017e2108ad2804b04c40ec8ad880170e7c266800b004a10948e4875d03ca36ec8a28e850b960222012c00b00be009401980db00e602641d7916700962af455c82bb1499036e26e84cd081a108420e8ab9153e000c06d407389a6002c012803300e612f40b58b4909ca0bf481280e680e7134c00584dd00be00cc2668abd000601cc2438aa30846036e067919f06124a9c0f58619068e3fba039c03300be2af456a800b0e72139c06e902502e1002e02f80250066002c1d78abd157e07fc0b581d9157210740628a988017017c09d80250066133404c81f502ea002c20e8177097a036c0148aa505be011c6748b21095629cc35d86790b5e0a3c22b87070e1212a432a807281b72a6455f804719d22c8453b86bb0cf2036a0bbc23b157905d60ba8421083a2b5455c8ad7153e12f47a98b2082eb0b0c09882df03b2011c9468ad5157a2a043f087e9037e0a3c07c8ff51012295c57184e70d76121c39d8aa303d60c22098cad701622b7202fc13b004a00cc266843d00be04c40af90c5239212c43ae8815214e36ea098c4b9058605440628175083a2a940988aa282eb12e44688add154a37f4244846282a312e404c81f504e6120c24a882705be3fdc6fe8adc80bf12e409d80250066017c06b809922ce083c0b98175083a12240a84175953e2a8c15d8a4882a3139c78e825f01cd035e25c843d0586134c1398483104e039c06b8ff7204a046452b405f89721d9c0a8805f08422b5456b81318d062c8202fc8d115ae2b74589805f026215bc1da415189720b0c04c81f504e6120c41384951fee0b7c0e4413b804a00cc0008a6d0276298c1d7809909a605ac53484250052297c0bb841d066e3f1c3ae8a6e8277000453684bd087a04ec0a88a6f218a472404c814709a6120c06b415183b20cdc20e848306f2297a09dca6d097a29a410c816b02f2430c0f8402580660b0c00089b7139612f409d89c1075e02642698151139a137401289c7005211048e489bd02ea121c24a4025897a14cc58983c110fe0a844de87c3004a21b20a8c001136e00cc4e5813b13820ebc04c84bd05be2c4c4e38029137a121c19b413b897a1a0c6fe84071102220c4dc88090f0609cc76c8099066a26d2026c61708d900ce0008151139200cc2068421083a013456980e182762aea026c2d7099a2b4c21e839f0bb64a047668679061a14ec1368099161e070a019ca6b13920b5c1cf82c3030600cc26e838b15760ebc1ac80af063605ec04c817f0356450c3f48ad30846202410083c480670b5c1cf84cd006610942ed92811d9a14ec136809915b62aec16f802905ea0804579403385ae0e7c266876900664344869809903ea173c5698adb157606fc02381b3009a295453f817b01f202d41e880e083070b0c0aa84cd02be0b5c1c584dd087a1c4c1cf8ad303062c3c2449293086e2a8418084230025060e27383cf105e09f43c18a7f03560c5c0ef4151858600040a581f306ce08640d08183097205442068421083a2b5c54f84d505be4a3424a87e1034a09aa0c1c14b03e60d9c0d0839f05862ae40ff8abf05be06fc9468a4d0fc21fa47fa880915c60f541e286bb0bea067c04d8099008e121c53b8a99051e0b9c211873b06d6060c0f5850881371c4c1cf84cd09b20c0c11284b500ee10dc04d4151829607cc0008049097223440f18aa508460a5c2cc80970732062c0c78343041e02640a6815104e5078e0a581f306ce068425c88d115ae000410c82c3078e1224413882f079e1f043c1928d07a6094c150814d03c60cfc04c824b044e42ac0bd41a1858606844e689c105be12e4946849511a21f842a88483081a3fd41b1421994d2298c4db845514dd085e4138ff714d637f456c4201890e2a820aac4b90273234456d400b83e60b0c00584bd00962b7401482df154604e417a400b83e60b0c00088d109ca2bd455f8add104e20bc0a882ff00523fdc3c1828f154a1c8414c8155090e19e4114800b045d078e33c8229053e07e20efc23109d907762cc829723f1))) (q (q (ReplayFast.packedGroup 6 0x43148618a3f147628a416e801e8067002c0018a331366105c0008a2b058212ec272882f0f060e241ad8a2d145205f452091f320c628fc1c08a3a8017012c01980630066012c25d800b0586133c16b803d139202ac20b88d100a21f8c3f387e9100a1e5440480d501b2139c272805309320ef41dc85af0b7a0dcc81d80370eb60552028c1ab03022b6a01ec9c909e62b4a019c04b0016000c019803d00a23b641c4807302021b640438a57236a26d2039ca81236a26e2028c7e30fd23fdc404881f10e202240f490c515b900f6025800b00a20a5c15e8167058600f412987e910120cf40d084f303d22b5a01ec297057a059c25d86d9010e0bfc94687e910120cf40d0861109e607a42a0803c80a3000402480030016012c01984bb01e2040414b82bd020e0cf40bd823700a20e2412b87e9028620240c5818509ce13942cc820f09aa15448f984f315ad01464dc84f314f900ce25d8001136e13cc20b803314d223443af820314dd012e0058003000201445ba8a61156201cc8c5804b0cf2112c2038a7480e729845538683164209545598313062e0eda034c2b50eb2022a028c00b00062abc280804b067a149a025c9bf05860eec559928d09aa23443f083ef000a3fd40288aac8017002c039804b00c708ac56c403394da46d44db402985ba295a005c00b0132134c0bd80a905ae01cc25d804b099200a40008a6b00c6026c053875b21a216bc1f18033082e26d2031c71b048e018c04a882f0f0601a2053c9a301370b0c04a8827105e1f043c1928d07120a844dc848b14f90256269917115a501ce0018aaf00970264014800b0026000c5ba82c309a601cc0258095236a0bec4da40959396295c20b83fe80970004014800b09a601cc02580132392022422891b5138d022656a84f31395012e00982c314da0e040258a6880e7134c014800b0026000c5ba82c3156201cc1898b130d5e12545568679090e1d743df8a9680e700a4005801300062ac426989bf02d64724556401385ae0e6a005c0990002000c0148013155e2c3c29384d309c6209c4178ff70f06002c04480731579022600084cf05ae29ac1c480699db2272452a8a7f251a13cc13c81648027000c01480010026026400185270002134c2808069082e26dc038c9c1004e272a034c4e50996209c41789cb1fee1e0c94684f3070a0b6490a404b94da472417d8146807f2b5455c802714d100ce16184e515ea209c15082dd0f8206c405589b4802729845548aa7002609cc41787831db20e240b18a4a8053000c0148099006600fc02582df251a1fa440482a880972acc25d804a807f00fc16f928d0fc21f9c3f48ff50efe20246d78ae303d20a9c35d8a75152e0a3c0348b7515622b7c295406985ae117434e912f155a1c2421081ae807f2acc8da84f315ba117456b40338052000c000809903ea149c01f8ab30066012e20b8138807f149c16182df11a2125420b83f88067149c04c81f505862acc5378abf015613cc20b827302a22b5c57a882721020a848f0402983ea00a400189bf139a0b7c4e4803308ba0a4c4e54033938e029c8b84029813207d4161802880570a3c3af80650afa4992014c003141a27344e082df07e1004e5308aa7004e2ac2005c81f192e145453040038006002c5174003807e13340018071007e000c019806900160264009802900560a9c542402b89a628044fa84bd090e138a009c09904e613344fc808909ba057c25886130eba472421d874e8007000c1d7800b007e000c26d80690e2a13341cf815f086e00ac94983430846004c06080b5012900ae5478a89078e2a12001c069007e002c26680010132134c139804b01360a9c01584dd000602c48cf80cf015e414a058cb6902d62db2057c39f0612467c067842303d61a848118347080100ae1fd802b16f1026e26689fd140227e426e800301620f0420689f50612467c06781eb254e0d1c3b8404b80d20264139803f0016026c0a580af00961034211847309cd02be5bc80eb0789026e13989f906ce27fa034c03f099a01a404d807182be184c90d8437164601c204dc099007e01a401988271fee002c0008a5d15260b1c01384bd0e422a2454886790cfa00a43ae8459150a36f42438eb51c7e04a40d34069904e3fdc0058069151e14cc549406980d200fc005830302ce2a42034c00b0132134c034809b151e05ac549409b801600fc0a58a9080d3209c7fb803f001627f42998a01029627fa01fc00b145e000400590d9007e26ec034809b0c520ea452e8a93097a139420e8a8500522a24548802704a2026204dc9bb104e3fdc4128ff5099a297454984bd1bfa0f945448679152200a48c5845708b22a14545842d095210cc1868327083a08d4147809b0666042c066409b890e20a440088251026119c866837e81132dec0148b6b08e60a02034c03f03e6002c548405f85160e8a01fc03f00162a3c54890d902d62a4c2108a9506ce2a2425c8383148e017c04c806905b20b8c538828f0db2040c1b5824880d30d9c54484b90e5a17d40cf809a80bf43641b38a8909721394414877f104a3fd411a805f0d361a3c090819f02f601a405c80b50059017e14790d303f206bc2f085cf00d21c2201fc9bb001700fc0058a3c807f00fc04480ed00be10f40058a3f097a02ec1d78a3709a60f6c2728487015e036a05dc00b007e) (ReplayFast.packedGroup 6 0x27044dd80030062272c25e89c900ce26ec00182d323ba03a400689cd0036378422c8bbf095210cc01e89bd065a00142c48144807b109c190811a806b000c195800d139a00c44e584bd13920b4c1398483004e209c80589b71fee1b0414a89b91fce0f244dd403183ee2722014c41702f9008608784e080370314014800d15ae006c5298aad03d220bc3c1802115aa071c54740218052003456b8aad15a6006c0f4882f0f06000c529850714d200845474029818a00a400680c103ea006c0188ab314b200f425d9171105e1e0c01a824f000500c6018838300962dd2018c147149612ec0188a468097131c00680c30b5e0b5c3d0831e807b00345378ab3097600c454a4029801a03040fa801b0a4e03d4412882f1fea1e0c01481b9070600f401ac035038e2a5201ec00d0036149c06081f501ea20947fa882f0f0600a40dc838300030004006850715b500a6006819d0a4e00c40148fe9148d00c600682ff038900a60068a59152a0086160835a803700344e389b5139a064406289be801b00a400d84e9005200048e7800d028e00c416e802900020cac00d803d097a0b1402580210171012e018803d058a12f40148001003600844e4403d8052000400d835304e22b62018c0290002473c00681470052000419584d3003600c425e8a910eba0cec05880a3150d00c6014800100362a4490b8a92805300a4001801b089e003c1698031082500be16984e1203100a6001802f0656006c0068147007a00a402b80130095015e00d800d005e27ac25e82c5004100a6006814700060cac017803d003600a42ef804b85ba29b406f8a60805f09c400dc02f0002006c38a82eb176a081a017c00d14d2000c017803d001a0cac26991b9007f29841d88a6c805f006c006802f00060c1c5a2402f800600bc00d80c100fe104c8f98d8500c619cc9579173007100be00d91f3018202640068453136e1084017403d801a297200dc00d0036000c195804b007a00fc17c84dd020a0df434982b302fe03dc37887568097000c1f3803d801a051c00d82dd00060cac01e803f1392012c8e7813e8097000c1958b4915b100fe0a382dd136e29b41c78a68807b000c01e91cf007a000c195801b139204fc0258003001e027c01f404b812a2aba01fc17b016602a427d8829105e1e543c180d9053201f413d835506fa04cc159816f0d2e137408e8bb10dd61d5a01ec00d14d500a600689e88037006c05384d30052003400180b5151e26ec21084e5104e3fdc52e8a93150e16d438e867906a900a62808a908037003452e91cf00050036006800280271d7402e400d802612f400d800d05820164010c32b09a61d7458183e105b200fa009c0030036016401e8013001a0b048dc844f065600a42698b7513960084558401b8006003c04c84d3007a46e402c8013001a0b04111801b097a015c09f84e5104e20bc7fb87830e420d6c33c80871bc24094025841280af271c22889be8037003c04c84d3007a46e402c8013001a0b0456a801b16ea272c1ff83ef14ae409402b403d8182016400682c1007a026426980030eba2c0c16c85010bbe0f8458a803f881a2bd201ec003013246e4269800d058200f40138072807b01642808b1509a600341608223007a409402b89cb07de00fa01ecb1509a600a401f83ef142a0fa44f1400d81820264032803d0992000c1698117151e01643ae83e11b76455c2138a850d920034243815703de38fc35081bd1fca08b475a403d807a01640328013000646e45498451150d019602c850100c902c6060809904e613944fc841716dd019606080991526009c5444059818a02ec001827115a602ec0328a91000609c403f89c900b202be25d8aae80b30164060809909a60b0405883ff07de20bc52a82db0f0629fc14c827b015d019606280bb00ca000c1388ad280cb030404c83dd0c5202c4417878315220e24032800314fe18949784065858206aa017c2d7005e36143128065017e06240bd40cd85160dac27080fd21a903168dc80028183003c00140bb8006003c05d82d308264594018c2eb0c2a022c0188d8481772a4456c8003001e026418891b9139202e606f8aae816b46e458c40b189a6016427240afa5e205340ae40a78656000a051c9bb104e1f041ec8a2f05f2028a02ec4250c2636ec8ab92770d920172051cdbb22ae10a2032c03103cd002e0058064813701f42bf400b868a002a045c2092041022655e8273158d021e5298381149501ce55383811571018e16a84c7025e028a030c5b504fa3f4202fc4830385014e2838268806f0b4c0304031806200da028c1a30005012e0718220806f0ae4133400b88ba0d22001c00300162a42001c00b145e002c01b80030096105c4dd404b853602ac4dd40038006002c549403d89a62a2a001c03d01320cf40198003001600dc01e80990a02066404e90d915122a3c2dc81ed03c22a1201ec037001600f422e875f210216bc26989bb151202ac20b848303da2a142138fc6807b134c16b80370016000c01e869d0f4205ec22c85af01520c3425d89bb151e105c0d480f4807b00040248037001629744dd8a89151e0b1c055841704e6120c2dc8393104a20a40118a471fea1dfc03e91f30c7208d42b7805e806f002c0018a868067019415e81090449002e0058a3d0016000c519803309aa134c52080990a02)) (q (ReplayFast.packedGroup 6 0x29ec51c8aab088e2b42015c001089e00ac568401380021c6c00281d50742004c8f2803111b62b2c53d8a39042609f41c485b7025600b43f087e706522adc33c86810cfa1f343bf819508b237848cf8327095210cc54e811f083e180431b86390d76151412d8259091a03cc7234031a372004e00082c923ca2b2c53d80131555009e002800b004e000400280210e36003481283a0805b0b241788161092e05b2010c00100422b3a013c28f041608c40a6804502a5008600080210006009c015c04714f5008600080270006135c005800500420124015800d14722b2c16f8d8b0fc21f9c7fa87950e7a1cfc35d85f500020a3c0a681b706ca02fc54e817b083e4002010c005099e008400540278002002c5678001000a47cc5684021814a0082002c005004e00a6000802380462712013c00114cd008e00080d2803f000416e82c9143e283c4f8801389860182002c0010016008c5288003138a070400f8005004e28e485a8aab00262b440238a7b01f20a3c0c981c719d21f8c35d81ad0b5e41e40f580fd021e01ac13a40278002070416980e92372477455584c30d5e19e46f08459177e12a421a8433007a1384421832d0b120a5c1068e7a803f000c0028001038229445658001038e007c3f18aab23720abc51c40238006001400dc0010382003e67d8ab6801700045664005800229440008acf00020014001800d159a07cc22e908103ee2aac55b85af147202ac867800b0f8a2c2454e400d80022712002c00500022b3a002c00500022942002c00100060b0400284d7037e2b2a004c859155500160008ad1138a001c3ac8acc80072a34000c01b000600048dc8023014e01440068b75001e00140048629004e105c1d98ab0804f18a416f8b650d820ecc540400996ea0b7c269813f16ca13943608827150229d453e8ff7068100160078023014e0014001800d09a6065c1698051001229b401f83b2801f008c0538003001a2dd4023800f005229d2007c005006204fc0be400d8006003c00680270976149c45a8a60804f000c00681f7004e003c01182df048600b2006c027001e008c16f8003001a04fc01684bb0a4e298402983cc805b000c0538b650d8229fc2838a5a804f003c389802305be001400187f714c212ec20b872d0bea4bc2007c02305be029c26980050006011c0078a7514fe12ec0eb81c514f9003e2678003001e0014173803503960c9419792f10f160332011c0c5004500261438efb00120e52011c023004e029c016800d150e08d435f81e8805b000c0188004804f00140018027014e134c0cb82d3001a04fc2728a8f150e2a4c412882708a216d47fa8ff714ba36a411a82870cf2048a011c003237200140018027099e0b4c01b8111064a0cbc543853d0166105c0168022806f009c09f80350045009e25d8a868047029c269800d09ca20947fa82348003000c006800123722aca000c0a709a60014001819705a6006c00684bb082e1394413882f1fee1e0c54a800115ba102c90f83410b5e19e456b8265041202cc0e68023007629ba011c00500060b4c053800d0712009c5418abf005a14fc22c4001801a000c00081f715b500060068005014e12ec269801b082e139454a882f0f06000453782c10046094a01ac023000900c61698030805b065c17381bb00ea00b2011c4cf0006008405280228063031c30b802d8412065c17381bb0116056c10f80810399008e0018197001a0b9c01084f90ed200da00dc9c9000a000c053819709a6008c016801b13760b7c4db89cb239e034425e82c5137e26e41c086c1138e2d941048035081a04f44e0804d22f500b600180230a0e26da011c01b0046029c4dd82df008e00c40628b8b1372000c16991dd016603a406284c9000a065c17380f9005a004435d810f16ca07ec0478209061500c603880a68047088c002800305a6075c26780a5237226ec011869d23ba03a43d084591bc244f4726843503ba0042011c0a7000600148dc801b141a011c01089ef028229f2010c4cf032e0b4c173821d03760844008812102b203240f3401b801a2732002c0050036295c4da800d14b2031452380211495006e0018005003607dc52a4021882e0762002c03105ca1354002801b00060cac1698023097a015c26480c523ba012c01081c704aa07643f08679081a3fd422b8bbf0e7e12a423f402180060b4c8ee80a9018a0b94543841703d22d9441486c10f2a29c406c80f900fa008202bc02300060cac2ef84d50e22015c02c8273105e1e0c0e38273104e3fdc4128ff5004e120c21784bd00060b4c0068235150e29741478fe70cf21c846d4805f053a0c6202ccaa703d220bc3c181c71511015e172804b81722a42011c00306560b9401180c500962dd45588a9315b2105c5b2817d0d8229b430e8a808097117445a8a6b015e0b9426a8aaf062a2a42011c0030bbe000c169800f06560b9426a8711001a149c0258ad9157a02242e18ab1085e209420b8ff501220a3c549849502fa0a7453687db047e3bec33c86931bba017c2a1830f075a2a8c04d802280970b941958527001e135438884cf03ee072c1928a91155e2c3c55d8679092a45ac20b842f00be0a7416088250fb60eb45358537004500c6002800d00060cac0628ab3152a105c17f8b490006006c314800d0a3a2b6a002c0c5003600344e682e5006a) (q (ReplayFast.packedGroup 5 0x4249401180362b3a001c001000a026400582d30022000c00986d100f200341d0812d041209941588113016e02cc28784d901ca024c93140138006004400280990016004c00a80fb06c2039200ac005013201bc01140138002002c0018013002a0e844e24015800a430c04c4013800a0264008806f0a96000e00080050132002c00186d90022453c03c86d1001a0e84169881505da00aa001c00100222054002809900160b4c10291dd00de032c6c983a70006004c00a83a1002e040408482ed022e129c15f866f0b2a1c2200bc2d3002d005600089e713c227ec510849b1431004e26c8713099e045405284b508fa089421b83fd02d2004c00c400385a6001404c8011001608148ee84d90a0243140c6801d0212041c8dc8117003e128c25b808308ee0ff41a6875705660b640018001000e00842b7858f0df6005433b85af033600e2010c0010e12062c33c81270d5e2d0c1448b5c803b001404c801105a6081400bc519022d00560008017003a005200bc00105321f9c3bf8017003b09bc2608ab6802f00045e08baf083218e2008c00100160b4c00280990042004400b86cb001a0e84096801d004e065c104802f01f642cc159848503f900ae0e981da804f000400e8017000a026400586d90022378c010800d07421b2c36a81d302ad0076000800b0042004400683a106e2002c14b8001002e002c169801d000a026400886d905da076c010800d074202341ae40178002008400880050132002c00b800d07420b4c01380fb09c2045c252836100a9009e0028099002e008e26c8022802f001473680988023004401080050132002c16984db0da2010400b80230212041c07d91b909c2477408b84a3094a11dc02a90c522ce311c09a804f039e062a00fc00113ce27844fd801f1441005e002809900161b4473640158002241a008c0010042002c00280990022005c00a86cb004e00341d08209025a00bc01580fb216500ae0cb82b3052e025c1ae81fc804f03fc1a5807a802f004400280992186002a008c021000a026400582d3002e009c0088101020e03ec17684e1022e129402a801508ea076c2c780ac8023001404c82d30016008400b802704ba128c0084015800a005404c4027803a3adc1a5808f0db20bb40ed82970b3204dc1cc8397071a14ec8cb4017800a026400b800a804711ec28c80118872004200aceb705a638d486380148043001404c800b099e045403c847d069e431c00840138d1e1c9c8d88038800b0004011800114ce0004013800b000600841648005001a004c015833923ca29ec51c827d025600b410a8ab70cf22b4442984a9051900ae01591c90002) (ReplayFast.packedGroup 4 0x5200045468003099a002c0028099000e0004004800b000a026400690c30022299a006c0010012250c533800f159d002600180050132002c16b8303044a0494181833d0e26133426c839f044a4a4c03b86f10e4e0092001c00b000a026400184c9000f462c13f8148800700340008009000e000c0098af1165a2ddc5b38b8316e21a0c05585bf0e4a36444cf4013800e000c0008a39230a2b3a004c0070016000c0028099001a00241a1809723e1002600085ef15ee0e8400086d1010a430c1a18611041e041c78a8f2d00da3472003c001000a02640058003013a005c0038a19006600045028a0f061e27442158a1f082216e47c48f851f021c9c0da4007800a026400580330002027400b80030092002c215800700122bc45968b7716ce2e045b8830f083e16e414b8f4500b63e1411487271f0d00260008003000a02640058069013a005c21584cf0e26004c4a182f50fc6201400a810d008605ec05e8de50142136400c8403230212d423884370e121a6c0908a3915a22adc5288009159500560008005013201a44a182f50fc62014215809d0032005454e40198002001c37d81f90b5e000451c8ab7153a2b2c55580ab01dd005e002809903c2002a00ac2ad03a2005420d836f1f1500561bd88c68027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33290 : (runProg 6 (evenMask 217) (s33290,get4 s33290 0) p33290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1198,(R (R Z4857 u72 72) u96 96),Z1198,Z1198⟩,⟨(R u103 Z2024 103),Z6148,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2809,(R Z7169 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3878,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5256 u15 15) u79 79),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2241,(R Z6488 u24 24),Z2241,Z2241⟩,⟨Z2964,(R Z7500 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z548 76),Z4374,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5501 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6763 u64 64) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3096,(R Z7641 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R u84 Z1034 84),Z4672,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1845,(R (R Z5743 u96 96) u112 112),Z1845,Z1845⟩,⟨(R u84 Z2661 84),(R Z7030 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3337,(R Z7741 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,(R (R Z4896 u72 72) u112 112),Z1304,Z1304⟩,⟨Z2050,(R (R Z6232 u64 64) u74 74),Z2050,Z2050⟩,⟨Z2831,(R Z7257 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z227 65),(R Z4023 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z5274 u15 15) u60 60) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R Z6544 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z7537,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4470 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R (R Z5578 u60 60) u112 112),Z1752,Z1752⟩,⟨(R u49 Z2527 49),Z6829,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),(R Z7662 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1091,(R Z4707 u112 112),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z5797 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2687 49),Z7085,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3418,Z7772,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1357 u74 74),(R (R Z5221 u15 15) u79 79),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2150,Z6360,Z2150,Z2150⟩,⟨Z2873,(R Z7285 u74 74),Z2873,Z2873⟩⟩,⟨⟨Z303,(R (R Z4207 u15 15) u79 79),Z303,Z303⟩,⟨(R u29 Z1501 29),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),(R Z6604 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3018,(R Z7576 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z934,(R Z4528 u96 96),Z934,Z934⟩,⟨(R Z1791 u39 39),(R Z5643 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z6854,Z2574,Z2574⟩,⟨Z3242,(R (R Z7687 u24 24) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1135,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1135,Z1135⟩,⟨Z1951,(R Z5864 u112 112),Z1951,Z1951⟩,⟨Z2755,(R Z7110 u24 24),Z2755,Z2755⟩,⟨Z3528,(R Z7799 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,(R (R Z5238 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2199,(R Z6424 u108 108),Z2199,Z2199⟩,⟨Z2890,(R Z7355 u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),(R Z5426 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6676,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3043,(R Z7604 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4603 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,(R Z5705 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z6931 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3311 u112 112),(R Z7711 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4821 u72 72) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2004 103),Z6012,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2777,(R Z7138 u108 108),Z2777,Z2777⟩,⟨Z3614,(R (R Z7822 u64 64) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3677,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1231,(R Z4866 u72 72),Z1231,Z1231⟩,⟨(R u103 Z2028 103),(R Z6184 u74 74),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2816 103),(R Z7218 u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3883,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1443,(R (R (R Z5261 u15 15) u79 79) u96 96),Z1443,Z1443⟩,⟨Z2253,Z6504,Z2253,Z2253⟩,⟨(R Z2969 u60 60),(R Z7507 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4404 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5527 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6796,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3102 u108 108),(R (R Z7645 u24 24) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4682 u60 60),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1851,(R Z5758 u60 60),Z1851,Z1851⟩,⟨Z2665,(R (R Z7041 u24 24) u74 74),Z2665,Z2665⟩,⟨Z3355,(R Z7747 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1322,(R (R Z5208 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2068,Z6252,Z2068,Z2068⟩,⟨Z2840,(R Z7262 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z247,(R (R Z4039 u60 60) u72 72),Z247,Z247⟩,⟨(R u29 Z1483 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,Z7541,Z2990,Z2990⟩⟩,⟨⟨Z900,Z4487,Z900,Z900⟩,⟨Z1759,(R Z5595 u60 60),Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3196,(R (R Z7666 u24 24) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7096,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3488,(R Z7778 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1362,(R (R Z5225 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2157,(R Z6376 u108 108),Z2157,Z2157⟩,⟨Z2877,(R Z7320 u24 24),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4215 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1507 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6628 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3026,(R Z7587 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R Z959 u20 20),(R Z4550 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,Z5665,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6860,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3254,(R Z7696 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z1140,(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79),Z1140,Z1140⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨Z2762,(R Z7114 u24 24),Z2762,Z2762⟩,⟨Z3536,Z7803,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3852,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,(R (R Z5243 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨(R u49 Z2895 49),Z7364,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z4243 u15 15) u60 60) u79 79),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1592 93),(R Z5438 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6684,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3048,Z7608,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1022 84),Z4618,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1828,(R Z5713 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7725,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1180,(R (R Z4835 u60 60) u72 72),Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R Z6025 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2781,Z7143,Z2781,Z2781⟩,⟨Z3618,Z7844,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,(R Z4872 u72 72),Z1254,Z1254⟩,⟨Z2042,(R Z6200 u74 74),Z2042,Z2042⟩,⟨Z2820,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2820,Z2820⟩⟩,⟨⟨(R u84 Z177 84),Z3959,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6520,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2975,Z7522,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4430,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1733,(R Z5533 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7653 u24 24) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1042,Z4691,Z1042,Z1042⟩,⟨(R Z1865 u108 108),(R Z5776 u60 60),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2670 84),Z7054,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3375,(R Z7751 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1330,(R (R Z5212 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R Z7266 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4194 u15 15) u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1488 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,(R Z7545 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z907 u20 20),(R Z4496 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z5610,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6845,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3206,(R (R Z7670 u24 24) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z1119 u24 24),Z4730,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1937,(R Z5810 u112 112),Z1937,Z1937⟩,⟨Z2743,(R Z7100 u108 108),Z2743,Z2743⟩,⟨Z3495,Z7783,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1370,(R (R (R Z5230 u15 15) u79 79) u112 112),Z1370,Z1370⟩,⟨Z2179,Z6392,Z2179,Z2179⟩,⟨Z2882,(R Z7334 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z366,(R (R Z4220 u15 15) u79 79),Z366,Z366⟩,⟨(R u93 Z1533 93),(R (R (R Z5306 u15 15) u79 79) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R Z6644 u108 108),Z2382,Z2382⟩,⟨Z3031,(R Z7596 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u84 Z969 84),(R Z4578 u60 60),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1810 103),Z5670,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R Z6864 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3259,Z7701,Z3259,Z3259⟩⟩,⟨⟨Z1145,(R (R Z4808 u72 72) u112 112),Z1145,Z1145⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨Z2769,Z7120,Z2769,Z2769⟩,⟨Z3581,Z7810,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1408,(R (R (R Z5247 u15 15) u79 79) u96 96),Z1408,Z1408⟩,⟨Z2232,(R Z6456 u24 24),Z2232,Z2232⟩,⟨(R u113 Z2933 113),Z7371,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R (R Z4248 u15 15) u79 79),Z512,Z512⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5459 u96 96) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6700 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3079,(R Z7612 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4655 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1832,(R (R Z5720 u96 96) u112 112),Z1832,Z1832⟩,⟨(R Z2649 u60 60),(R Z7002 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩,⟨⟨Z1184,(R (R Z4844 u72 72) u112 112),Z1184,Z1184⟩,⟨(R u103 Z2013 103),Z6052,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,Z7148,Z2785,Z2785⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R (R Z4884 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,(R Z6216 u74 74),Z2046,Z2046⟩,⟨(R u103 Z2827 103),(R Z7248 u74 74),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z194,(R Z3991 u72 72),Z194,Z194⟩,⟨(R u29 Z1468 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R Z6532 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2982,Z7531,Z2982,Z2982⟩⟩,⟨⟨Z830,Z4456,Z830,Z830⟩,⟨Z1737,Z5542,Z1737,Z1737⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7657 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4696 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),Z5784,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2674 84),Z7059,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3399,Z7761,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1351,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z6288,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7271 u64 64) u74 74),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4199 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1493 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2998,(R Z7567 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z923 84),(R Z4504 u60 60),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1786 u39 39),Z5616,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6849 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3211,(R Z7680 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1127,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1127,Z1127⟩,⟨Z1946,(R Z5846 u112 112),Z1946,Z1946⟩,⟨Z2750,Z7104,Z2750,Z2750⟩,⟨Z3501,Z7792,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R (R Z5234 u15 15) u79 79),Z1382,Z1382⟩,⟨(R (R Z2188 u74 74) u108 108),Z6408,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2886,(R (R Z7342 u24 24) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4231 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1553,(R (R (R Z5310 u15 15) u60 60) u79 79),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6660,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3035,Z7600,Z3035,Z3035⟩⟩,⟨⟨Z979,Z4595,Z979,Z979⟩,⟨Z1820,Z5697,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3291,Z7706,Z3291,Z3291⟩⟩,⟨⟨Z1161,(R (R Z4815 u72 72) u96 96),Z1161,Z1161⟩,⟨Z1971,(R Z6001 u108 108),Z1971,Z1971⟩,⟨Z2773,(R Z7130 u108 108),Z2773,Z2773⟩,⟨Z3589,(R Z7818 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1412,(R (R Z5252 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2237 u108 108),(R Z6472 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,(R (R Z7382 u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z541 76),Z4318,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5489 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6730 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3087,(R Z7634 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4664 u60 60),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1836,(R Z5734 u96 96),Z1836,Z1836⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7016 u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3326,Z7737,Z3326,Z3326⟩⟩,⟨⟨Z1193,(R (R Z4852 u72 72) u96 96),Z1193,Z1193⟩,⟨(R u103 Z2020 103),Z6116,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2796,(R (R Z7157 u64 64) u108 108),Z2796,Z2796⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1199,(R Z4859 u72 72),Z1199,Z1199⟩,⟨(R u103 Z2025 103),Z6152,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2810 u39 39),(R Z7180 u74 74),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z163 u12 12),Z3879,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5257 u15 15) u79 79),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2243,(R (R Z6492 u24 24) u64 64),Z2243,Z2243⟩,⟨Z2965,(R Z7503 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z558,(R Z4378 u96 96),Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5502 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6766,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3099 u108 108),(R (R Z7642 u24 24) u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4675 u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,(R (R Z5745 u96 96) u112 112),Z1847,Z1847⟩,⟨Z2662,(R Z7035 u64 64),Z2662,Z2662⟩,⟨Z3339,Z7742,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R (R Z4898 u60 60) u72 72),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z6240,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),(R (R Z7258 u74 74) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4030 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1475 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,(R Z7538 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R Z5580 u112 112),Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z6830,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R Z7663 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1095,(R Z4708 u112 112),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z5799 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),Z7086,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3422,Z7774,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1358 u74 74),(R (R Z5222 u15 15) u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2151,Z6364,Z2151,Z2151⟩,⟨Z2874,(R (R Z7291 u64 64) u74 74),Z2874,Z2874⟩⟩,⟨⟨Z306,(R (R (R Z4210 u15 15) u79 79) u96 96),Z306,Z306⟩,⟨(R u29 Z1502 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6608,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3020 u60 60),(R (R Z7577 u24 24) u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,(R (R Z4536 u96 96) u112 112),Z936,Z936⟩,⟨(R u103 Z1796 103),(R Z5645 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,(R Z6855 u64 64),Z2575,Z2575⟩,⟨Z3243,Z7688,Z3243,Z3243⟩⟩,⟨⟨Z1136,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1136,Z1136⟩,⟨Z1954,(R Z5865 u112 112),Z1954,Z1954⟩,⟨Z2756,(R (R Z7111 u24 24) u108 108),Z2756,Z2756⟩,⟨Z3531,(R Z7800 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,(R (R Z5240 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2203,Z6428,Z2203,Z2203⟩,⟨Z2891,(R Z7361 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4238 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1566 29),(R Z5428 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6680,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3044,(R Z7605 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4604 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3312 u96 96),(R Z7712 u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1175,(R Z4824 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2006 103),Z6016,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2778,Z7139,Z2778,Z2778⟩,⟨Z3615,(R Z7825 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1234 84),(R Z4867 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2029 103),(R (R Z6188 u24 24) u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R Z7219 u74 74),Z2817,Z2817⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3886,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6508 u108 108),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),(R (R Z7511 u24 24) u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4414,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5529 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3103 u108 108),(R Z7646 u24 24),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4684 u60 60),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1854,Z5759,Z1854,Z1854⟩,⟨(R u84 Z2667 84),(R Z7043 u74 74),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3357,(R Z7748 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1323,(R (R Z5209 u15 15) u79 79),Z1323,Z1323⟩,⟨(R (R Z2082 u72 72) u112 112),Z6256,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2841,(R Z7263 u74 74),Z2841,Z2841⟩⟩,⟨⟨Z263,(R Z4042 u72 72),Z263,Z263⟩,⟨(R u93 Z1484 93),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩,⟨⟨(R Z904 u20 20),Z4488,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1760,(R Z5598 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3198,(R (R Z7667 u24 24) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z1116 u24 24),Z4719,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1930,(R Z5807 u112 112),Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z7097,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3489,(R Z7779 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1365,(R (R Z5226 u15 15) u79 79),Z1365,Z1365⟩,⟨Z2158,Z6380,Z2158,Z2158⟩,⟨Z2878,Z7323,Z2878,Z2878⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4216 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1509 29),(R (R (R Z5303 u15 15) u79 79) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z6632 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3028,Z7588,Z3028,Z3028⟩⟩,⟨⟨(R Z960 u20 20),Z4564,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,Z5666,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6861,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,Z7697,Z3255,Z3255⟩⟩,⟨⟨Z1142,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1142,Z1142⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨Z2763,(R (R Z7117 u24 24) u64 64),Z2763,Z2763⟩,⟨Z3564,Z7804,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R (R (R Z5244 u15 15) u60 60) u79 79),Z1404,Z1404⟩,⟨Z2229,Z6444,Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z7365,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R (R Z4244 u15 15) u60 60) u79 79),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1594 93),Z5439,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3049,Z7609,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1023 84),Z4619,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1829,(R (R Z5714 u60 60) u96 96),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z6991 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7726 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1181,(R Z4836 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R Z6027 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2782,(R Z7144 u64 64),Z2782,Z2782⟩,⟨Z3619,Z7846,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1255 29),(R (R Z4873 u60 60) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R Z6204 u74 74),Z2043,Z2043⟩,⟨(R u103 Z2821 103),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1454 84),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z7523,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4443,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1734,(R Z5535 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z5777,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2671,Z7055,Z2671,Z2671⟩,⟨Z3385,(R Z7752 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1337,(R (R Z5213 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6276,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2861 u64 64),(R Z7267 u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4195 u15 15) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1489 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6576 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2995,(R Z7546 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z920 84),Z4498,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6846,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3207,(R (R Z7671 u24 24) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z4769 u15 15) u72 72) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1940,(R Z5811 u60 60),Z1940,Z1940⟩,⟨Z2745,Z7101,Z2745,Z2745⟩,⟨Z3496,Z7785,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,(R (R Z5231 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6396,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2883,(R Z7335 u24 24),Z2883,Z2883⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4226 u15 15) u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z5307 u15 15) u60 60) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2383 45),(R Z6648 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3032,Z7597,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z970 84),Z4582,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,Z5671,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6865 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3260,Z7703,Z3260,Z3260⟩⟩,⟨⟨Z1146,(R Z4809 u72 72),Z1146,Z1146⟩,⟨Z1967,Z5992,Z1967,Z1967⟩,⟨Z2770,(R Z7121 u108 108),Z2770,Z2770⟩,⟨Z3582,Z7813,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,(R (R Z5248 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2233,(R Z6460 u24 24),Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z7373,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z532,(R (R Z4250 u15 15) u79 79),Z532,Z532⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5461 u60 60) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6704,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3080,(R (R Z7617 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4656 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1833,(R (R Z5722 u60 60) u96 96),Z1833,Z1833⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7008 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3320,(R Z7734 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z1186,(R (R Z4846 u60 60) u72 72),Z1186,Z1186⟩,⟨(R u103 Z2015 103),Z6080,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2786,Z7150,Z2786,Z2786⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R Z4887 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,(R Z6220 u74 74),Z2047,Z2047⟩,⟨Z2828,(R Z7249 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z195 1),(R Z4002 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1470 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z6533,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2983,(R Z7532 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4458 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5553,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R Z6819 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R (R Z7659 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4700 u60 60) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),Z5785,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2675,Z7060,Z2675,Z2675⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1354 u74 74),(R (R Z5218 u15 15) u79 79),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2133,(R Z6292 u64 64),Z2133,Z2133⟩,⟨Z2867,(R (R Z7272 u74 74) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4202 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1495 93),(R (R (R Z5295 u15 15) u60 60) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R Z7569 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z924 84),Z4506,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1787 u39 39),Z5621,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3233 u64 64),(R (R Z7681 u24 24) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1132,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),Z1132,Z1132⟩,⟨Z1947,Z5849,Z1947,Z1947⟩,⟨Z2752,Z7105,Z2752,Z2752⟩,⟨Z3503,(R Z7795 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1383,(R (R Z5235 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨Z2887,Z7345,Z2887,Z2887⟩⟩,⟨⟨Z406,(R (R (R Z4233 u15 15) u79 79) u112 112),Z406,Z406⟩,⟨(R u29 Z1554 29),(R (R (R Z5311 u15 15) u60 60) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6664,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,Z7601,Z3037,Z3037⟩⟩,⟨⟨Z980,Z4596,Z980,Z980⟩,⟨Z1821,(R Z5698 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3292,Z7707,Z3292,Z3292⟩⟩,⟨⟨Z1166,(R Z4816 u72 72),Z1166,Z1166⟩,⟨Z1972,(R Z6003 u108 108),Z1972,Z1972⟩,⟨Z2774,Z7131,Z2774,Z2774⟩,⟨Z3591,(R Z7819 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1413,(R (R (R Z5253 u15 15) u79 79) u112 112),Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R Z6476 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2952,Z7390,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z542 76),Z4322,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z6741 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3089,(R Z7635 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1031 84),Z4668,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,(R (R Z5735 u60 60) u96 96),Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7017 u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3328,Z7738,Z3328,Z3328⟩⟩,⟨⟨Z1195,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6120,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2802,(R Z7162 u64 64),Z2802,Z2802⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,(R (R Z4863 u72 72) u112 112),Z1200,Z1200⟩,⟨(R u103 Z2026 103),(R Z6168 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2813 u39 39),(R Z7206 u74 74),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1441 84),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2244,Z6496,Z2244,Z2244⟩,⟨(R Z2967 u60 60),(R Z7504 u24 24),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4381,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6770,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3100,(R Z7643 u24 24),Z3100,Z3100⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4676 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,(R (R Z5750 u60 60) u96 96),Z1848,Z1848⟩,⟨(R u84 Z2663 84),(R Z7037 u74 74),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1316,(R Z4899 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2059 103),Z6244,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2833 103),(R Z7259 u74 74),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4032 u72 72) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1476 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,(R Z7539 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5588,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6832 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,(R Z7664 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z1102,(R Z4710 u60 60),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5800,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z7087,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3424,(R Z7775 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1359 u74 74),(R (R Z5223 u15 15) u79 79),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2152,Z6368,Z2152,Z2152⟩,⟨Z2875,Z7311,Z2875,Z2875⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1504 29),(R (R (R Z5300 u15 15) u60 60) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6612,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3021 u60 60),Z7579,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4538 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1797 103),(R Z5647 u60 60),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),(R Z6856 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3244,Z7689,Z3244,Z3244⟩⟩,⟨⟨Z1137,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1137,Z1137⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨Z2757,(R Z7112 u24 24),Z2757,Z2757⟩,⟨Z3533,(R Z7801 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1400,(R (R Z5241 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨Z2892,Z7362,Z2892,Z2892⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4239 u15 15) u79 79),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6681,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3046,Z7606,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1020 84),Z4606,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1826,(R Z5708 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6958 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7717 u64 64) u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1177,(R (R Z4827 u72 72) u96 96),Z1177,Z1177⟩,⟨(R u103 Z2007 103),Z6020,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2779,Z7140,Z2779,Z2779⟩,⟨Z3616,(R (R Z7831 u64 64) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1240 84),(R Z4869 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,(R Z6192 u74 74),Z2030,Z2030⟩,⟨Z2818,(R (R Z7229 u24 24) u74 74),Z2818,Z2818⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3946,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1448 84),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6512,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2972 u60 60),Z7514,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4418,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6798,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3104 u108 108),(R (R Z7651 u24 24) u64 64),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u84 Z1040 84),Z4688,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨Z2668,(R Z7044 u74 74),Z2668,Z2668⟩,⟨Z3359,(R Z7749 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1327,(R (R Z5210 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z2843,(R (R Z7264 u64 64) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R Z268 u14 14),(R Z4046 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1485 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6568 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,Z7543,Z2992,Z2992⟩⟩,⟨⟨(R Z905 u20 20),Z4492,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,(R (R Z5603 u96 96) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z6841 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3202,(R (R Z7668 u24 24) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4726 u60 60),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1931,(R (R Z5808 u60 60) u112 112),Z1931,Z1931⟩,⟨Z2731,Z7098,Z2731,Z2731⟩,⟨Z3491,(R Z7780 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R (R Z5228 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2159,Z6384,Z2159,Z2159⟩,⟨Z2880,Z7324,Z2880,Z2880⟩⟩,⟨⟨Z354,(R (R Z4218 u15 15) u79 79),Z354,Z354⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6636 u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3029,Z7589,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z967 84),Z4568,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),Z5668,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R Z6862 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3257,(R Z7698 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z1143,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1143,Z1143⟩,⟨Z1964,Z5980,Z1964,Z1964⟩,⟨Z2764,Z7118,Z2764,Z2764⟩,⟨Z3572,Z7805,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,(R (R Z5245 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2230,(R Z6448 u64 64),Z2230,Z2230⟩,⟨(R u113 Z2927 113),Z7366,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4246 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5441,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2492 49),Z6692,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3050,Z7610,Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1024 84),Z4651,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1830,(R Z5715 u96 96),Z1830,Z1830⟩,⟨Z2626,Z6992,Z2626,Z2626⟩,⟨Z3317,(R Z7729 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1182,(R Z4837 u72 72),Z1182,Z1182⟩,⟨(R u103 Z2011 103),(R Z6028 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2783,(R Z7145 u108 108),Z2783,Z2783⟩,⟨Z3620,(R Z7848 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1261 29),(R Z4874 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2044,(R (R Z6208 u74 74) u108 108),Z2044,Z2044⟩,⟨Z2822,(R Z7240 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1455 76),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2299 45),Z6528,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,(R Z7524 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4451 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1735,(R (R Z5539 u60 60) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6809,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7655 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4694 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1867,(R Z5782 u112 112),Z1867,Z1867⟩,⟨(R u84 Z2672 84),(R Z7056 u24 24),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3395,(R (R Z7753 u64 64) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1342,(R (R Z5215 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6280,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7268 u74 74),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4196 u15 15) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1490 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6580,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2996,(R (R Z7551 u64 64) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u84 Z921 84),Z4499,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1773,(R Z5612 u112 112),Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3208,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z1124,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1124,Z1124⟩,⟨Z1943,(R Z5843 u112 112),Z1943,Z1943⟩,⟨Z2748,Z7102,Z2748,Z2748⟩,⟨Z3498,(R Z7786 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,(R (R (R Z5232 u15 15) u60 60) u79 79),Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6400 u64 64),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2884,(R (R Z7336 u24 24) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4227 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1535 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3033,(R Z7598 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z971 84),Z4587,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R Z5690 u60 60),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6866 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3261,(R Z7704 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1148,(R Z4811 u72 72),Z1148,Z1148⟩,⟨Z1968,Z5996,Z1968,Z1968⟩,⟨Z2771,(R Z7127 u64 64),Z2771,Z2771⟩,⟨Z3585,(R Z7816 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R (R Z5249 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2235,(R Z6464 u24 24),Z2235,Z2235⟩,⟨(R u113 Z2939 113),(R Z7376 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4251 u15 15) u79 79),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5470 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6708 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3082,Z7625,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1028 84),Z4660,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1834,(R Z5723 u96 96),Z1834,Z1834⟩,⟨(R Z2651 u20 20),(R Z7009 u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3324,Z7735,Z3324,Z3324⟩⟩,⟨⟨Z1190,(R (R Z4849 u72 72) u96 96),Z1190,Z1190⟩,⟨(R u103 Z2016 103),Z6084,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,(R Z7152 u108 108),Z2787,Z2787⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z4888 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R Z6224 u74 74),Z2048,Z2048⟩,⟨(R u103 Z2829 103),(R (R Z7250 u74 74) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4006 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),Z6536,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2984,Z7533,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4459 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R Z5554 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z6824 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),(R (R Z7660 u24 24) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4704 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1894 u39 39),(R Z5786 u60 60),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,Z7062,Z2681,Z2681⟩,⟨Z3413,(R Z7769 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,(R (R (R Z5219 u15 15) u60 60) u79 79),Z1355,Z1355⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨Z2868,(R (R Z7273 u74 74) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4203 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1497 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3011,(R Z7570 u24 24),Z3011,Z3011⟩⟩,⟨⟨Z926,Z4508,Z926,Z926⟩,⟨(R Z1788 u39 39),Z5623,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3234 u64 64),(R (R Z7684 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1133,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1133,Z1133⟩,⟨Z1948,(R Z5861 u60 60),Z1948,Z1948⟩,⟨Z2753,(R Z7108 u24 24),Z2753,Z2753⟩,⟨Z3505,(R Z7797 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1386,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1386,Z1386⟩,⟨Z2197,Z6416,Z2197,Z2197⟩,⟨Z2888,(R Z7352 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6668,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3038,Z7602,Z3038,Z3038⟩⟩,⟨⟨Z988,Z4597,Z988,Z988⟩,⟨Z1822,(R Z5700 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3295,Z7708,Z3295,Z3295⟩⟩,⟨⟨Z1167,(R Z4817 u72 72),Z1167,Z1167⟩,⟨Z1974,(R Z6004 u108 108),Z1974,Z1974⟩,⟨Z2775,Z7133,Z2775,Z2775⟩,⟨Z3596,(R Z7820 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1414,(R (R Z5254 u15 15) u79 79),Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z6480 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2953,Z7492,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z546 76),Z4336,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6747 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3091,(R (R Z7636 u24 24) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u84 Z1032 84),Z4670,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1838,(R Z5736 u96 96),Z1838,Z1838⟩,⟨Z2659,(R (R Z7021 u64 64) u108 108),Z2659,Z2659⟩,⟨Z3331,Z7739,Z3331,Z3331⟩⟩,⟨⟨Z1196,(R (R Z4855 u72 72) u96 96),Z1196,Z1196⟩,⟨(R u103 Z2022 103),(R Z6124 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,Z7165,Z2805,Z2805⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1228 84),(R Z4864 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2027 103),(R Z6180 u74 74),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2815,(R Z7207 u74 74),Z2815,Z2815⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3881,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u76 Z1442 76),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2247,Z6500,Z2247,Z2247⟩,⟨(R Z2968 u60 60),(R (R Z7505 u24 24) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4402 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6778 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3101 u108 108),(R Z7644 u24 24),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z1037 84),Z4680,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨(R u84 Z2664 84),(R Z7040 u74 74),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3352,Z7745,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1321,(R Z4903 u72 72),Z1321,Z1321⟩,⟨(R u103 Z2062 103),(R Z6248 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2835,(R Z7261 u74 74),Z2835,Z2835⟩⟩,⟨⟨(R Z244 u77 77),(R Z4034 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1477 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z7540,Z2989,Z2989⟩⟩,⟨⟨Z883,Z4480,Z883,Z883⟩,⟨Z1755,Z5592,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6838 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3195,(R Z7665 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z1112,Z4714,Z1112,Z1112⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5801,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R Z7095 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3427,(R Z7776 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,(R (R (R Z5224 u15 15) u79 79) u96 96),Z1360,Z1360⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨Z2876,Z7312,Z2876,Z2876⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4212 u15 15) u79 79) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1505 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6620,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3023 u60 60),Z7580,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4546 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1798 103),Z5648,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3246,(R Z7690 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z1139,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1139,Z1139⟩,⟨Z1961,(R Z5964 u74 74),Z1961,Z1961⟩,⟨Z2759,(R Z7113 u24 24),Z2759,Z2759⟩,⟨Z3534,(R (R Z7802 u64 64) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1401,(R (R (R Z5242 u15 15) u79 79) u112 112),Z1401,Z1401⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨Z2893,(R Z7363 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z4242 u15 15) u60 60) u79 79),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6683,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3047,Z7607,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1021 84),Z4614,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,(R (R Z5712 u96 96) u112 112),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z6970 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7722 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1179,(R (R Z4833 u72 72) u112 112),Z1179,Z1179⟩,⟨(R u103 Z2008 103),Z6024,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2780,Z7141,Z2780,Z2780⟩,⟨Z3617,Z7835,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4871 u72 72) u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2041,(R Z6196 u74 74),Z2041,Z2041⟩,⟨(R u103 Z2819 103),(R (R Z7230 u24 24) u74 74),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z176 76),Z3950,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1449 76),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6516,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2973,(R Z7521 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4422,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1723,(R Z5532 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z6799 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7652 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1041 84),Z4690,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1857,(R Z5771 u60 60),Z1857,Z1857⟩,⟨(R u84 Z2669 84),(R Z7045 u74 74),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3373,(R Z7750 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1329,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R Z6268 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R (R Z7265 u74 74) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z270,(R Z4047 u72 72),Z270,Z270⟩,⟨(R u93 Z1486 93),(R (R (R Z5282 u15 15) u60 60) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6569,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z7544,Z2993,Z2993⟩⟩,⟨⟨(R Z906 u20 20),(R Z4494 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,(R (R Z5605 u60 60) u96 96),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6842,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3205,(R (R Z7669 u24 24) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4728 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1936,(R Z5809 u112 112),Z1936,Z1936⟩,⟨Z2734,Z7099,Z2734,Z2734⟩,⟨Z3493,(R (R Z7781 u64 64) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3821,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1369,(R (R Z5229 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2170,Z6388,Z2170,Z2170⟩,⟨Z2881,(R Z7332 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z360,(R (R Z4219 u15 15) u79 79),Z360,Z360⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R Z5305 u15 15) u79 79) u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6640 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3030,(R Z7590 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z968 84),Z4574,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),(R Z5669 u60 60),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z6863 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3258,Z7699,Z3258,Z3258⟩⟩,⟨⟨Z1144,(R Z4804 u72 72),Z1144,Z1144⟩,⟨Z1965,(R Z5984 u24 24),Z1965,Z1965⟩,⟨Z2768,Z7119,Z2768,Z2768⟩,⟨Z3575,(R Z7807 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1407,(R (R Z5246 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2231,(R Z6452 u24 24),Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z7369 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4247 u15 15) u79 79),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5451 u60 60),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2493 49),Z6696,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3051,(R Z7611 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1025 84),Z4652,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1831,(R Z5718 u96 96),Z1831,Z1831⟩,⟨Z2628,(R Z6994 u108 108),Z2628,Z2628⟩,⟨Z3318,(R Z7731 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1183,(R Z4840 u72 72),Z1183,Z1183⟩,⟨(R u103 Z2012 103),(R Z6036 u74 74),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2784,Z7146,Z2784,Z2784⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R Z4875 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R Z6212 u74 74),Z2045,Z2045⟩,⟨(R u103 Z2823 103),(R (R Z7247 u64 64) u74 74),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5268 u15 15) u79 79),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2301 45),(R Z6529 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2979,(R Z7530 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4452 u112 112),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1736,(R Z5540 u96 96),Z1736,Z1736⟩,⟨Z2522,(R Z6811 u108 108),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7656 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4695 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),(R Z5783 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2673 84),Z7057,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3397,(R Z7758 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,(R (R Z5216 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7269 u74 74),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4198 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1492 93),(R (R (R Z5293 u15 15) u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z2997,Z7559,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z922 84),Z4500,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1774,(R Z5614 u60 60),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6848,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3209,(R Z7679 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z1125,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1125,Z1125⟩,⟨Z1945,(R (R Z5844 u60 60) u112 112),Z1945,Z1945⟩,⟨Z2749,Z7103,Z2749,Z2749⟩,⟨Z3500,Z7789,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,(R (R Z5233 u15 15) u79 79),Z1381,Z1381⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6404 u24 24),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2885,(R Z7341 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4230 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5309 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2394 45),Z6656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,Z7599,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z972 84),Z4588,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6867 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3263,(R Z7705 u108 108),Z3263,Z3263⟩⟩,⟨⟨Z1160,(R Z4814 u72 72),Z1160,Z1160⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨Z2772,Z7128,Z2772,Z2772⟩,⟨Z3586,(R Z7817 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1411,(R (R Z5251 u15 15) u79 79),Z1411,Z1411⟩,⟨(R Z2236 u108 108),(R (R Z6468 u24 24) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,(R Z7377 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5476 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6712 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,(R Z7631 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4663 u60 60),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1835,(R (R Z5733 u96 96) u112 112),Z1835,Z1835⟩,⟨(R (R Z2652 u20 20) u60 60),Z7014,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3325,Z7736,Z3325,Z3325⟩⟩,⟨⟨Z1191,(R (R Z4850 u72 72) u96 96),Z1191,Z1191⟩,⟨(R u103 Z2019 103),(R Z6104 u74 74),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2789,(R Z7156 u108 108),Z2789,Z2789⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),(R (R Z4894 u72 72) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,(R Z6228 u74 74),Z2049,Z2049⟩,⟨(R u103 Z2830 103),(R (R Z7256 u64 64) u74 74),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4014 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1472 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6540,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,Z7535,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5577 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),(R Z7661 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4706 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5787 u60 60),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z7064,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3417,Z7770,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1356 u74 74),(R (R Z5220 u15 15) u79 79),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2144,(R Z6356 u24 24),Z2144,Z2144⟩,⟨Z2871,(R (R (R Z7277 u64 64) u74 74) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z300,(R (R Z4206 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5297 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2334 45),(R Z6600 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3012,(R (R Z7571 u24 24) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨Z1789,(R Z5635 u60 60),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3235 u64 64),(R (R Z7686 u24 24) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1134,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1134,Z1134⟩,⟨Z1950,(R (R Z5863 u60 60) u112 112),Z1950,Z1950⟩,⟨Z2754,(R Z7109 u24 24),Z2754,Z2754⟩,⟨Z3506,(R Z7798 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,(R (R Z5237 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,⟨Z2889,Z7353,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1557 29),(R Z5420 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u64 64),(R Z6672 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3042,Z7603,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1016 84),Z4600,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,Z5704,Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3301,Z7709,Z3301,Z3301⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4819 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨Z2776,Z7137,Z2776,Z2776⟩,⟨Z3613,(R Z7821 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z148,Z3877,Z148,Z148⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5255 u15 15) u60 60) u79 79),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2240 u108 108),(R Z6484 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2963,Z7493,Z2963,Z2963⟩⟩,⟨⟨(R u76 Z547 76),(R Z4359 u60 60),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5500 u60 60) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6757 u74 74) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3093,(R Z7638 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1033 84),Z4671,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1839,(R (R Z5740 u60 60) u96 96),Z1839,Z1839⟩,⟨Z2660,Z7029,Z2660,Z2660⟩,⟨Z3335,(R Z7740 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z1197,(R (R (R Z4856 u60 60) u72 72) u96 96),Z1197,Z1197⟩,⟨(R u103 Z2023 103),Z6132,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),(R Z7166 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33290 ok33290)
