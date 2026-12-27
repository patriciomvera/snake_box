import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s26769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918844288233209928) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 9371864818334892130348) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 1130533259983028262) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 972885277557784644) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1006739467) (lf 100067235446812) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 139650057355348) (lf 417835) (lf 417835)) (node (lf 16443547845) (lf 138004547862608) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 118209782145159) (lf 94563637493790) (lf 118209782145159) (lf 118209782145159)) (node (lf 12027736542807803314182) (lf 1144052852273938528) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057627309) (lf 8560262102494514708488) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)) (node (node (lf 8486322024707362447522) (lf 1144009974139043886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271052884082760) (lf 1071941932995690510) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577880243) (lf 792723699739787300) (lf 16577880243) (lf 16577880243)) (lf 112161461657676))) (node (node (node (lf 1089541) (lf 138551552344148) (lf 1089541) (lf 1089541)) (node (lf 11879702697) (lf 963869287981432878) (lf 11879702697) (lf 11879702697)) (node (lf 8523604055) (lf 1062946279485440048) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 129749620490310) (lf 3416479) (lf 3416479))) (node (node (lf 13758472325) (lf 139650057355292) (lf 13758472325) (lf 13758472325)) (node (lf 9224227824150015983770) (lf 1135019268498227276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527)) (lf 3227975)) (node (node (lf 253979) (lf 12215287838) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 85221278613512) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666995246) (lf 140746884251660) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 11275624476)) (node (node (lf 1044931881915957384) (lf 1135017068535447624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48934106488855) (lf 1062934734143586324) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800691) (lf 140748494864420) (lf 8523800691) (lf 8523800691)) (lf 900814494413422636))) (node (node (node (lf 11074117765) (lf 1144046259834699888) (lf 11074117765) (lf 11074117765)) (node (lf 1378164161560985618) (lf 918829987938271278) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 1071984262045827152) (lf 3244303) (lf 3244303))) (node (node (lf 9597722761) (lf 1135019264605519900) (lf 9597722761) (lf 9597722761)) (node (lf 2089151) (lf 1135017065582428232) (lf 2089151) (lf 2089151)) (node (lf 8855486620552901755048) (lf 639585918575034376) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539287)) (node (node (lf 1368227) (lf 1144024264971190302) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 1130484879725854732) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9372026984762366017710) (lf 140747018469390) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 138546787147804)) (node (node (lf 90673421238059478307651620) (lf 1135039058768003184) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510288983) (lf 1130533258909286422) (lf 6510288983) (lf 6510288983)) (node (lf 974965) (lf 9076861025044543668262) (lf 974965) (lf 974965)) (lf 900827139535339566))) (node (node (node (lf 4765048839) (lf 112161460944924) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 9372080992216517935150) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 129752774836294) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 12013723795) (lf 1144052852273938460) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 117654187327572) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 7969786148149640167432) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 8412490009117514285188) (lf 138546787385374) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062970472097464516) (lf 1130531059214909452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 140747421122580) (lf 132507192107185) (lf 132507192107185)) (lf 13087014942)) (node (node (lf 26941189316623) (lf 1135006073687605292) (lf 26941189316623) (lf 26941189316623)) (node (lf 778315) (lf 1130533259848810532) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 8560262124484747264048) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 12080382019)))) (node (node (node (node (lf 1204357) (lf 1144024269602144328) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651726) (lf 963864884700430380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510321693) (lf 1130538757541249062) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002353) (lf 1098986069003206724) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 13624270987) (lf 963865983540641820) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 1144031965176905814) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 138005219033168) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 1135001672419213342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453701) (lf 698136016694919176) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 1153002877862707212) (lf 139104127393965) (lf 139104127393965)) (lf 3416479)) (node (node (lf 97318121824421) (lf 12080971860) (lf 97318121824421) (lf 97318121824421)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 7969876235535350530084) (lf 68727329415253) (lf 68727329415253)) (lf 11275075619))) (node (node (node (lf 4630585349) (lf 117660831187030) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 1144013273076580398) (lf 16174686383) (lf 16174686383)) (node (lf 17114587351) (lf 1098975076504469552) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 140751984590918) (lf 3547567) (lf 3547567))) (node (node (lf 25840603750411) (lf 12214599708) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548469) (lf 139650191573076) (lf 1548469) (lf 1548469)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 10478164998020038606868) (lf 12080381982) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333810761) (lf 1044920334828765192) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194343) (lf 738668409583337486) (lf 16175194343) (lf 16175194343)) (lf 12080930844)) (node (node (lf 90068884478223274941366282) (lf 1080976072030158924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 1130538756333289492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 882796791127900198) (lf 140204310421687) (lf 140204310421687)) (lf 107213927120940))) (node (node (node (lf 13221798021) (lf 94560953024540) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 95663954755630) (lf 12282388627) (lf 12282388627)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1099008059235991632) (lf 3391773) (lf 3391773))) (node (node (lf 11879440521) (lf 131948912214044) (lf 11879440521) (lf 11879440521)) (node (lf 1564849) (lf 112156629172300) (lf 1564849) (lf 1564849)) (node (lf 1925227) (lf 9002677715489687502856) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 1315075282931302404) (lf 1080976068271767582) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946225) (lf 6493929535256949604372) (lf 62129856946225) (lf 62129856946225)) (lf 11275624478)) (node (node (lf 130303739125925) (lf 819750801236148268) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385289) (lf 1130538756467507222) (lf 5973385289) (lf 5973385289)) (node (lf 958553) (lf 7969876242132420296752) (lf 958553) (lf 958553)) (lf 1080971124630487086))) (node (node (node (lf 10134610055) (lf 138549740404764) (lf 10134610055) (lf 10134610055)) (node (lf 135802505322663) (lf 918844287226576968) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315693637) (lf 134150821412934) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 46731190509587) (lf 12215189534) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926090784102505085681668) (lf 131948912312404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792233005) (lf 8560172030501967134728) (lf 68726792233005) (lf 68726792233005)) (lf 3342697)) (node (node (lf 1324083581831888902) (lf 1144052852273938462) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347177) (lf 738672807629848598) (lf 141303419347177) (lf 141303419347177)) (lf 138551552344094)) (node (node (lf 61026049777679) (lf 963870387358842924) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056413) (lf 792724804284579878) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 8707908134668730171440) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 139650057658494)))) (node (node (node (node (lf 1204359) (lf 112163273048140) (lf 1204359) (lf 1204359)) (node (lf 62125695688749) (lf 1080958476085887020) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241755165) (lf 96767425691696) (lf 6241755165) (lf 6241755165)) (node (lf 141304291885296) (lf 8707836088069808390212) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 42333143932939) (lf 1144009971319816220) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564843) (lf 1135039059573309552) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 188425) (lf 900815587817930782) (lf 188425) (lf 188425)) (node (lf 48933703852103) (lf 747682759421771784) (lf 48933703852103) (lf 48933703852103)) (node (lf 9298240007368015970476) (lf 882782497476739084) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539325)) (node (node (lf 128104447402121) (lf 109963377967176) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972254741) (lf 85222083837972) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 1044925280483328036) (lf 139104664461493) (lf 139104664461493)) (lf 131954482937968))) (node (node (node (lf 2483200005) (lf 1144031966183538774) (lf 2483200005) (lf 2483200005)) (node (lf 1450157) (lf 963870387493060654) (lf 1450157) (lf 1450157)) (node (lf 1585320401457348696) (lf 140749300785200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227913) (lf 1108015258624950342) (lf 3227913) (lf 3227913))) (node (node (lf 1215997189164187654) (lf 918844280247222300) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980091061) (lf 1144031965311123542) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404841) (lf 140754334613612) (lf 132506789404841) (lf 132506789404841)) (lf 3227987)) (node (node (lf 10551960965571011592206) (lf 112162400469022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485861384) (lf 1071941932593037320) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194287) (lf 1153018271159943182) (lf 16175194287) (lf 16175194287)) (lf 5637693468)) (node (node (lf 11745452171) (lf 131952670539860) (lf 11745452171) (lf 11745452171)) (node (lf 1108004270019068054) (lf 1130494776001740822) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310192311) (lf 91264834388006) (lf 140204310192311) (lf 140204310192311)) (lf 94564442988588))) (node (node (node (lf 1543577607) (lf 112155286552604) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573477) (lf 8855401021365870575662) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 140753863868496) (lf 3522845) (lf 3522845))) (node (node (lf 1450125) (lf 1080981565829988380) (lf 1450125) (lf 1450125)) (node (lf 2105521) (lf 9298122895628379537484) (lf 2105521) (lf 2105521)) (node (lf 16040943819) (lf 675614716265152520) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 95119098552453) (lf 6443139102) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 882790748511567884) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695761) (lf 738671708118220820) (lf 62129722695761) (lf 62129722695761)) (lf 12080930846)) (node (node (lf 130303739076749) (lf 9297942734051098345516) (lf 130303739076749) (lf 130303739076749)) (node (lf 729161) (lf 1130500274499485732) (lf 729161) (lf 729161)) (node (lf 1040507) (lf 1044931877553094704) (lf 1040507) (lf 1040507)) (lf 12215287971))) (node (node (node (lf 1122313) (lf 100067101212700) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161174) (lf 112162266415180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778560549) (lf 17181139014) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 12080816274) (lf 11275075614) (lf 12080816274) (lf 12080816274)) (node (lf 125907840344261) (lf 1144052852273938516) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057873069) (lf 972852292208869384) (lf 132507057873069) (lf 132507057873069)) (lf 3162479)) (node (node (lf 10847144907794593103878) (lf 918828893258481708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15973564558) (lf 738675560569667598) (lf 15973564558) (lf 15973564558)) (node (lf 1153054011731837160) (lf 9076590800270807924758) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 107213927809068)) (node (node (lf 91277957943850287122169870) (lf 1144014372453990444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2056415) (lf 137999849930790) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 1153051258790969392) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 117660831891542)))) (node (node (node (node (lf 1597579) (lf 117660831105108) (lf 1597579) (lf 1597579)) (node (lf 167133284016172) (lf 9372080991117006307372) (lf 167133284016172) (lf 167133284016172)) (node (lf 1826911) (lf 972874286937866288) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 9076861041537218084932) (lf 3219847) (lf 3219847))) (node (node (lf 9887797121270128132100) (lf 117659824472092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466523) (lf 112162400534604) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 140754334449752) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 729109) (lf 95663954444318) (lf 729109) (lf 729109)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 972854491232124940) (lf 69826572574767) (lf 69826572574767)) (lf 3473791)) (node (node (lf 792726454291169416) (lf 139650191917182) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 102762974726248130400632852) (lf 972862741596012564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 1062939679261327396) (lf 134706416615604) (lf 134706416615604)) (lf 98967589584931))) (node (node (node (lf 10000343173) (lf 138551552344160) (lf 10000343173) (lf 10000343173)) (node (lf 16174686377) (lf 1144014372588208174) (lf 16174686377) (lf 16174686377)) (node (lf 843877) (lf 107762542051396) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 1098997064119550032) (lf 3195149) (lf 3195149))) (node (node (lf 1171591) (lf 112155823800348) (lf 1171591) (lf 1171591)) (node (lf 8523341871) (lf 1135039059707527280) (lf 8523341871) (lf 8523341871)) (node (lf 128108474212521) (lf 140754334679156) (lf 128108474212521) (lf 128108474212521)) (lf 3424597)) (node (node (lf 319523) (lf 131953610063902) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1130538755527983112) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718439) (lf 1044913185855422478) (lf 17114718439) (lf 17114718439)) (lf 117660831105052)) (node (node (lf 26941055082509) (lf 1144031964371599446) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 85222218055702) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280234678) (lf 972868784883367974) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1135014320024813612))) (node (node (node (lf 2617368583) (lf 131948911771676) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 1135002771931267118) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990819) (lf 118757658394694) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 9076870070726705397868) (lf 3490079) (lf 3490079))) (node (node (lf 1543675923) (lf 138546787385372) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 1144026463994642508) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 738665111048454152) (lf 68727060930667) (lf 68727060930667)) (lf 3514795)) (node (node (lf 125905424130181) (lf 1080981565829988382) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928820162573) (lf 85221547048972) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992464) (lf 1153029266679037972) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 112163272884254)) (node (node (lf 8707709976289488486540) (lf 98967589912620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777864) (lf 1130522264732368932) (lf 1777864) (lf 1777864)) (node (lf 2056427) (lf 1044931877553176624) (lf 2056427) (lf 2056427)) (lf 12080283683))) (node (node (node (lf 11342520453) (lf 94564442800156) (lf 11342520453) (lf 11342520453)) (node (lf 1007677) (lf 117659824472148) (lf 1007677) (lf 1007677)) (node (lf 15638241445) (lf 138003205521488) (lf 15638241445) (lf 15638241445)) (lf 3457327)) (node (node (lf 2080563219) (lf 783720896249823262) (lf 2080563219) (lf 2080563219)) (node (lf 8412634141899923931268) (lf 9372026971011221946454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823949) (lf 140746615734280) (lf 132507057823949) (lf 132507057823949)) (lf 3482023)) (node (node (lf 127005875314855) (lf 100067236446254) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395977) (lf 137998239318030) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011597586608) (lf 9076770944255903072278) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 109962437656611)) (node (node (lf 131403519221903) (lf 918828887621337132) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728667) (lf 1130522264866586662) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1044942872669372484) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 138550679928899))))) (node (node (node (node (node (lf 90119) (lf 109964249694280) (lf 90119) (lf 90119)) (node (lf 7010555477762724118670) (lf 963864884029325356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510321749) (lf 1071947981182058534) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 1044942872669454404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9597722763) (lf 900815587817930780) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558540946620442) (lf 117659824554070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443547813) (lf 130852286480464) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 100065692762246) (lf 963864884028997662) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217821732469624815622) (lf 9372081028500401651824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 1153040260990173192) (lf 139104127590605) (lf 139104127590605)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 12215287976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756680) (lf 1130534357884059662) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9224480056519836713138) (lf 1153018272636338212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163273637964))) (node (node (node (lf 872488965) (lf 139646433132611) (lf 872488965) (lf 872488965)) (node (lf 132503030849705) (lf 98967724228654) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376054815) (lf 1130533260654116912) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 130849266335814) (lf 3449251) (lf 3449251))) (node (node (lf 13758734477) (lf 112162400469020) (lf 13758734477) (lf 13758734477)) (node (lf 4094009373) (lf 1144026467752984652) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 1269907) (lf 112162266251294) (lf 1269907) (lf 1269907)) (node (lf 57730333745221) (lf 137997836746760) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203907735787) (lf 8707836057283482812428) (lf 140203907735787) (lf 140203907735787)) (lf 13087604764)) (node (node (lf 1044931881915941000) (lf 1144024267790205000) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 65426915254295) (lf 1130533258775068692) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800679) (lf 9076861023945032040484) (lf 8523800679) (lf 8523800679)) (lf 918828892922937388))) (node (node (node (lf 13221601413) (lf 1144052852273938499) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 8855355985369596788782) (lf 12282405043) (lf 12282405043)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 1108013059601662032) (lf 3424537) (lf 3424537))) (node (node (lf 1171597) (lf 1144026463994478620) (lf 1171597) (lf 1171597)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 1049465172316979368) (lf 6493920521460625080328) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067)) (node (node (lf 1400995) (lf 112155823800350) (lf 1400995) (lf 1400995)) (node (lf 127557845983368) (lf 698140415009931276) (lf 127557845983368) (lf 127557845983368)) (node (lf 1974385) (lf 1153040261392826382) (lf 1974385) (lf 1974385)) (lf 138551552344092)) (node (node (lf 90673421238059478307651596) (lf 1144046258022760560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 729175) (lf 1071941933532561430) (lf 729175) (lf 729175)) (node (lf 974953) (lf 1153052357631524902) (lf 974953) (lf 974953)) (lf 918841538044854318))) (node (node (node (lf 9597689991) (lf 117659019165724) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418983) (lf 112162401321036) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 138004547862598) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 94569274638366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 1080981565829988436) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 882780298453483528) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 8412526037914533249156) (lf 139646433230878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 990904631520952460) (lf 1062934733606715404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363561) (lf 9002983966861419020308) (lf 141303419363561) (lf 141303419363561)) (lf 131948912074782)) (node (node (lf 61026184060967) (lf 1144013272942362668) (lf 61026184060967) (lf 61026184060967)) (node (lf 104576584825608356753915930) (lf 1071946881670430756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 9002983982254581809200) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 13087703136)))) (node (node (node (node (lf 1335429) (lf 112163272949836) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 8855401020266358947884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8389369941) (lf 140754334040102) (lf 8389369941) (lf 8389369941)) (node (lf 17249067261) (lf 1107993268392165444) (lf 17249067261) (lf 17249067261))) (node (node (lf 7453250302387237781643) (lf 95663954444316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548443) (lf 131953475846240) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 17181139024) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 117659959222406) (lf 1144008871808172062) (lf 117659959222406) (lf 117659959222406)) (node (lf 48933166964805) (lf 698139315229851656) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167116) (lf 738667310071709708) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3441021)) (node (node (lf 92919941079177) (lf 12080971872) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 792718756500865044) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1153029267752779812) (lf 8389566565) (lf 8389566565)) (lf 11275624544))) (node (node (node (lf 1409392645) (lf 1080981571400237142) (lf 1409392645) (lf 1409392645)) (node (lf 11879686313) (lf 900819992709759022) (lf 11879686313) (lf 11879686313)) (node (lf 2089183) (lf 1130537658700693552) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 1062977062656868422) (lf 3383707) (lf 3383707))) (node (node (lf 25840603750407) (lf 131953610063900) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548461) (lf 117659958771798) (lf 1548461) (lf 1548461)) (node (lf 7584161865) (lf 1130537662727225452) (lf 7584161865) (lf 7584161865)) (lf 3178833)) (node (node (lf 10478164998020038606860) (lf 131953475846174) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852041) (lf 1130531058946473992) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 747675608838094862) (lf 132507192058031) (lf 132507192058031)) (lf 13087719452)) (node (node (lf 11745468587) (lf 1135019267558703180) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 140747891441684) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 882796791798988838) (lf 135805995245751) (lf 135805995245751)) (lf 963864884028997667))) (node (node (node (lf 7231862348606289805445) (lf 95660598870044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 1135002771931168814) (lf 16308953267) (lf 16308953267)) (node (lf 1990887) (lf 1098986071620747332) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 1108015258624950352) (lf 3440925) (lf 3440925))) (node (node (lf 1450127) (lf 138546787287068) (lf 1450127) (lf 1450127)) (node (lf 2105535) (lf 1080976068271833164) (lf 2105535) (lf 2105535)) (node (lf 7449976939) (lf 6124994647185017716744) (lf 7449976939) (lf 7449976939)) (lf 3539291)) (node (node (lf 10773348923200854310916) (lf 1135019264605519902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1925323) (lf 1130494775330652172) (lf 1925323) (lf 1925323)) (node (lf 62129856913489) (lf 675621313334919188) (lf 62129856913489) (lf 62129856913489)) (lf 13087604766)) (node (node (lf 97318390243469) (lf 7527055302971760164908) (lf 97318390243469) (lf 97318390243469)) (node (lf 729173) (lf 140754333909014) (lf 729173) (lf 729173)) (node (lf 860249) (lf 1153029268558086192) (lf 860249) (lf 860249)) (lf 1135014320159031342))) (node (node (node (lf 11208351879) (lf 139649252048924) (lf 11208351879) (lf 11208351879)) (node (lf 135801968320663) (lf 109963243061320) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693605) (lf 138005084799046) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 1946329093) (lf 109962437656606) (lf 1946329093) (lf 1946329093)) (node (lf 97926681079912863791333380) (lf 138546787385428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016382146554406048989228) (lf 8707745983091911983112) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861)) (node (node (lf 1324114368627269666) (lf 783720904437121068) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1062970472097415308) (lf 1130537656284774412) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057856689) (lf 747680006213517334) (lf 132507057856689) (lf 132507057856689)) (lf 139646432993310)) (node (node (lf 91276186993368266130636814) (lf 100067101638700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 8781695110963702595632) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 139651064430718)))) (node (node (node (node (lf 1335431) (lf 1080976073842098252) (lf 1335431) (lf 1335431)) (node (lf 167129056133164) (lf 1135001672419639340) (lf 167129056133164) (lf 167129056133164)) (node (lf 8389369885) (lf 138000521019440) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8781623064364780814404) (lf 3162371) (lf 3162371))) (node (node (lf 24740957888517) (lf 12215287836) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564827) (lf 1144046258828066928) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 729111) (lf 918829986595848222) (lf 729111) (lf 729111)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298226494919463764140) (lf 882782498147827724) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359103)) (node (node (lf 128104984289445) (lf 112162401222732) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327403610133) (lf 137998641971220) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908754148) (lf 140748494782500) (lf 138554908754148) (lf 138554908754148)) (lf 138549740724348))) (node (node (node (lf 4630683653) (lf 131952334995552) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 100067235856430) (lf 16174686381) (lf 16174686381)) (node (lf 1585320401457348688) (lf 140754334122032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 1044953867785797712) (lf 3293449) (lf 3293449))) (node (node (lf 11745222795) (lf 109956800512028) (lf 11745222795) (lf 11745222795)) (node (lf 16980091053) (lf 131953610063968) (lf 16980091053) (lf 16980091053)) (node (lf 128108608430249) (lf 1130537662861443182) (lf 128108608430249) (lf 128108608430249)) (lf 3342675)) (node (node (lf 10551960982613777399830) (lf 12214501406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906181) (lf 1130534357481406472) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718443) (lf 882783596988366862) (lf 17114718443) (lf 17114718443)) (lf 13086916636)) (node (node (lf 15772016811) (lf 138549740404820) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568621101206) (lf 792718756635082774) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 135805189939383) (lf 972868784883286054) (lf 135805189939383) (lf 135805189939383)) (lf 107213927219244))) (node (node (node (lf 2617319431) (lf 5637390364) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 9298122879135705120814) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 9076861052532334362712) (lf 3359007) (lf 3359007))) (node (node (lf 1450121) (lf 1135024762163740700) (lf 1450121) (lf 1450121)) (node (lf 140750240579760) (lf 9371909871923351961676) (lf 140750240579760) (lf 140750240579760)) (node (lf 16040943787) (lf 8707538817509052563464) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 125905692598437) (lf 131948912214046) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710733) (lf 1130511268005314572) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695729) (lf 9002749779680795328532) (lf 62129722695729) (lf 62129722695729)) (lf 13087719454)) (node (node (lf 6936768500368374268044) (lf 9371729710346070769708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777878) (lf 882795697320525860) (lf 1777878) (lf 1777878)) (node (lf 2072827) (lf 1107982273275805744) (lf 2072827) (lf 2072827)) (lf 109963243708488))) (node (node (node (lf 1188989884648439812) (lf 900814488306286620) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107986125593821334) (lf 1080976072835465292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906709733) (lf 17180876870) (lf 15906709733) (lf 15906709733)) (lf 3375405)) (node (node (lf 98966046916740) (lf 131952670539806) (lf 98966046916740) (lf 98966046916740)) (node (lf 112713432342661) (lf 1135024762163822678) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127639757) (lf 1044909887320539144) (lf 139104127639757) (lf 139104127639757)) (lf 3285391)) (node (node (lf 100617059377319) (lf 94569275064364) (lf 100617059377319) (lf 100617059377319)) (node (lf 130856783528078) (lf 747682759824424974) (lf 130856783528078) (lf 130856783528078)) (node (lf 1085498367919587504) (lf 972859988790345750) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 95668787241006)) (node (node (lf 91277957943850287122137102) (lf 7527172396562072010796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1826971) (lf 91269867634726) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 1153052358302613552) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 12214599715)))) (node (node (node (node (lf 1335443) (lf 6443139139) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 900818893198131246) (lf 11879702701) (lf 11879702701)) (node (lf 6510338135) (lf 1130522265537675312) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 1153051260133146692) (lf 3227907) (lf 3227907))) (node (node (lf 11610988683) (lf 12080381980) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 963882482657837132) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 1062977065811017832) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 729097) (lf 1080959575597105182) (lf 729097) (lf 729097)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 1044912086343794700) (lf 69826438324271) (lf 69826438324271)) (lf 3506559)) (node (node (lf 1044931881915957412) (lf 918844286421270600) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 102762974726248130400518164) (lf 1130522263658627092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 1071946878650286116) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 98967590559788))) (node (node (node (lf 11074084997) (lf 139646433230915) (lf 11074084997) (lf 11074084997)) (node (lf 16174686377) (lf 900815588623450158) (lf 16174686377) (lf 16174686377)) (node (lf 827427) (lf 138001863278660) (lf 827427) (lf 827427)) (node (lf 3244301) (lf 1108004263508508752) (lf 3244301) (lf 3244301))) (node (node (lf 1433743) (lf 963882476215304220) (lf 1433743) (lf 1433743)) (node (lf 8523341855) (lf 1144052856032051324) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 140754334695542) (lf 132506789159081) (lf 132506789159081)) (lf 3539285)) (node (node (lf 352291) (lf 138550679928862) (lf 352291) (lf 352291)) (node (lf 127557845983428) (lf 140747891343368) (lf 127557845983428) (lf 127557845983428)) (node (lf 140203773452463) (lf 140747018387470) (lf 140203773452463) (lf 140203773452463)) (lf 6442999836)) (node (node (lf 59926672416805) (lf 131952670539872) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973401685) (lf 137998776188950) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 1071947978161913894) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 98967723819043))) (node (node (node (lf 4764852231) (lf 138546786844700) (lf 4764852231) (lf 4764852231)) (node (lf 1098977826827436180) (lf 1144009971320225838) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1597603) (lf 138003205521478) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 9076897092324469669996) (lf 3522847) (lf 3522847))) (node (node (lf 3422740499) (lf 139646433230876) (lf 3422740499) (lf 3422740499)) (node (lf 614467) (lf 9298239989218691383372) (lf 614467) (lf 614467)) (node (lf 68726792478797) (lf 747672309632122888) (lf 68726792478797) (lf 68726792478797)) (lf 3162467)) (node (node (lf 99517413499013) (lf 1135024762163740702) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 137998105182220) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510795824) (lf 1098959680724058132) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 5637693470)) (node (node (lf 8707709974640019669132) (lf 963869287847215148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1062946276331094064) (lf 2072701) (lf 2072701)) (lf 13087703124))) (node (node (node (lf 13490004101) (lf 1080958476085461020) (lf 13490004101) (lf 13490004101)) (node (lf 516147) (lf 12080382036) (lf 516147) (lf 516147)) (node (lf 16443613413) (lf 127553751547984) (lf 16443613413) (lf 16443613413)) (lf 3506479)) (node (node (lf 2080563207) (lf 98967589584926) (lf 2080563207) (lf 2080563207)) (node (lf 1026930679425286276) (lf 9372081014206750490710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057823917) (lf 972852292208951304) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 100617059360903) (lf 900815594260594734) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418185) (lf 137998239399950) (lf 62127843418185) (lf 62127843418185)) (node (lf 1990771) (lf 1153040261929697302) (lf 1990771) (lf 1990771)) (lf 109962438402120)) (node (node (lf 96218744414351) (lf 918828888426643500) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 1062957271447289924) (lf 141304358953199) (lf 141304358953199)) (lf 138551552819324))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 94564443127852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 1062957271447371844) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476770955) (lf 918829986595848220) (lf 11476770955) (lf 11476770955)) (node (lf 1564861) (lf 1080981570393604182) (lf 1564861) (lf 1564861)) (node (lf 15369543845) (lf 138004682096720) (lf 15369543845) (lf 15369543845)) (lf 3277107)) (node (node (lf 117657878806662) (lf 94564442800158) (lf 117657878806662) (lf 117657878806662)) (node (lf 12027736550504384708614) (lf 698134917183275016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127590573) (lf 1153049057083326472) (lf 139104127590573) (lf 139104127590573)) (lf 3375485)) (node (node (lf 8486322021408760414342) (lf 109963243749448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839167571) (lf 140754333843470) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 882795691616272420) (lf 2007157) (lf 2007157)) (lf 11275624532))) (node (node (node (lf 1409359877) (lf 139651063988308) (lf 1409359877) (lf 1409359877)) (node (lf 1450159) (lf 1080962878293278766) (lf 1450159) (lf 1450159)) (node (lf 8523603999) (lf 1071953478740197424) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 17180524614) (lf 3482023) (lf 3482023))) (node (node (lf 918828891447050372) (lf 12214501404) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 12214599764) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 1130538761970434152) (lf 16577781927) (lf 16577781927)) (lf 3342663)) (node (node (lf 1269899) (lf 12080283678) (lf 1269899) (lf 1269899)) (node (lf 48933166948361) (lf 972862740790706184) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194347) (lf 9076861010750892507148) (lf 16175194347) (lf 16175194347)) (lf 107213926793244)) (node (node (lf 1400875) (lf 112161461010508) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 1071941933398343700) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 792724799251415078) (lf 8523800663) (lf 8523800663)) (lf 918841537910636588))) (node (node (node (lf 11074183301) (lf 1144052856904466556) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 9298077843139431333934) (lf 12148170899) (lf 12148170899)) (node (lf 1876163) (lf 1062957274601717828) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 140753058463824) (lf 3522841) (lf 3522841))) (node (node (lf 11879440525) (lf 117653516222492) (lf 11879440525) (lf 11879440525)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110232232) (lf 666607517010395144) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391835)) (node (node (lf 1466531) (lf 963882476215304222) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 738675560435449868) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856946281) (lf 9076861011850404134926) (lf 62129856946281) (lf 62129856946281)) (lf 139646432993308)) (node (node (lf 90673421238057828838834188) (lf 1144052855092527228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510288981) (lf 1130534358420930582) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 882802288686039088) (lf 974937) (lf 974937)) (lf 963877534318641198))) (node (node (node (lf 10134560903) (lf 11275075612) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418967) (lf 12215287904) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258181) (lf 130852286480454) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 1220629) (lf 95668786282526) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1135024762163740756) (lf 1613893) (lf 1613893)) (node (lf 68726792429645) (lf 882780299124572168) (lf 68726792429645) (lf 68726792429645)) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 1135039055815114782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 1130533258238197772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192074417) (lf 1153040261795479572) (lf 132507192074417) (lf 132507192074417)) (lf 131954482479134)) (node (node (lf 61026184060943) (lf 918834391085056044) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827037) (lf 140748495478820) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 9076770958549554233392) (lf 141304224719085) (lf 141304224719085)) (lf 138550546030716)))) (node (node (node (node (lf 1597573) (lf 963882483530252364) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 9298122878036193493036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820701) (lf 882802294390292528) (lf 6241820701) (lf 6241820701)) (node (lf 17249067249) (lf 140750642348100) (lf 17249067249) (lf 17249067249))) (node (node (lf 1155085) (lf 1080959575597105180) (lf 1155085) (lf 1155085)) (node (lf 2056381) (lf 138550545711200) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 17181925456) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 1543675913) (lf 98967723819038) (lf 1543675913) (lf 1543675913)) (node (lf 57729259987013) (lf 1130484879457419272) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167084) (lf 1153011673955860492) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473789)) (node (node (lf 128104447402149) (lf 138550546071676) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309182611) (lf 882790749048438804) (lf 16309182611) (lf 16309182611)) (node (lf 8389566549) (lf 90165322760228) (lf 8389566549) (lf 8389566549)) (lf 13087604832))) (node (node (node (lf 2483134469) (lf 1135024762163740739) (lf 2483134469) (lf 2483134469)) (node (lf 11879686313) (lf 918834391219273774) (lf 11879686313) (lf 11879686313)) (node (lf 12986944728738600517712) (lf 1107982275759226928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 1071984262045827142) (lf 3178761) (lf 3178761))) (node (node (lf 9961448981879698046982) (lf 138550679928860) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2072765) (lf 1080981570527821910) (lf 2072765) (lf 2072765)) (node (lf 13282160193960349040712) (lf 1108015261108060268) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211601)) (node (node (lf 85837127663780156267462668) (lf 138550545711134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874249) (lf 1062934733338279944) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114734831) (lf 1153012773601722382) (lf 17114734831) (lf 17114734831)) (lf 109964249595932)) (node (node (lf 11611234443) (lf 1144026466813460556) (lf 11611234443) (lf 11611234443)) (node (lf 1108007568621101266) (lf 140754333892628) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310323415) (lf 7969876236634862157862) (lf 140204310323415) (lf 140204310323415)) (lf 94564442800163))) (node (node (node (lf 1105927) (lf 12079841308) (lf 1105927) (lf 1105927)) (node (lf 16308920467) (lf 1144009971320127534) (lf 16308920467) (lf 16308920467)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 140753326932048) (lf 3473693) (lf 3473693))) (node (node (lf 1155209) (lf 139646433132572) (lf 1155209) (lf 1155209)) (node (lf 1548465) (lf 1135019264605585484) (lf 1548465) (lf 1548465)) (node (lf 16040960235) (lf 6493929528659879837704) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 1315106069256880132) (lf 1144026463994478622) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663115) (lf 792718755963994124) (lf 1663115) (lf 1663115)) (node (lf 62129856913457) (lf 8707538824106122330132) (lf 62129856913457) (lf 62129856913457)) (lf 107213926793246)) (node (node (lf 130304007577765) (lf 7895990184446622285868) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510288969) (lf 747687708499165220) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 96762392526896) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 1144009971319816227))) (node (node (node (lf 11208417415) (lf 783720896249823260) (lf 11208417415) (lf 11208417415)) (node (lf 855784546461073558) (lf 1144024268595511368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564549) (lf 135250333057094) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 5704491029) (lf 11274977310) (lf 5704491029) (lf 5704491029)) (node (lf 97926681115941660810297348) (lf 139646433230932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091627) (lf 1153029265873731592) (lf 139104396091627) (lf 139104396091627)) (lf 3244397)) (node (node (lf 10847144907794593103878) (lf 98967590600748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15973728458) (lf 1107970729880502284) (lf 15973728458) (lf 15973728458)) (node (lf 141303419347121) (lf 792716002487304214) (lf 141303419347121) (lf 141303419347121)) (lf 139651063988254)) (node (node (lf 91277957943850287122169894) (lf 1080963977670688812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8781713125362212110384) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 109964250497096)))) (node (node (node (node (lf 1597575) (lf 1135019269370642508) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497452) (lf 1144008871808598060) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16980353229) (lf 96767425773616) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 1153040265016705092) (lf 3187075) (lf 3187075))) (node (node (lf 42333143932933) (lf 112162266251292) (lf 42333143932933) (lf 42333143932933)) (node (lf 2056383) (lf 1144052855897833596) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663)) (lf 3195205)) (node (node (lf 172041) (lf 95663149137950) (lf 172041) (lf 172041)) (node (lf 44535120453641) (lf 792718755695558664) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 7969876222341210996748) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3383707)) (node (node (lf 128104447385737) (lf 117659959361622) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135043605) (lf 85222083919892) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 972867685371740196) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 138551552704636))) (node (node (node (lf 4630814725) (lf 131954482479200) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 1080963977804906542) (lf 16174686381) (lf 16174686381)) (node (lf 1585320401457315920) (lf 107762541969476) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 1062968266563715152) (lf 3326217) (lf 3326217))) (node (node (lf 1171595) (lf 109957605818396) (lf 1171595) (lf 1171595)) (node (lf 1564735) (lf 138550679928928) (lf 1564735) (lf 1564735)) (node (lf 132506789388489) (lf 1130538762373087342) (lf 132506789388489) (lf 132506789388489)) (lf 3375445)) (node (node (lf 10551960982613777399822) (lf 117659958689822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119310502109321) (lf 1098963530357309448) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 1153029266276384782) (lf 140203773485231) (lf 140203773485231)) (lf 117653515821084)) (node (node (lf 8633859947400709554314) (lf 117659019247702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553951382) (lf 1130500273559961622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280365782) (lf 1044926379994955814) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 1080958479508570156))) (node (node (node (lf 4764803079) (lf 117653515780124) (lf 4764803079) (lf 4764803079)) (node (lf 846776247694688404) (lf 9371909855430677545006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925283) (lf 10402529350) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 8781713156148537688168) (lf 3408159) (lf 3408159))) (node (node (lf 96766553849992) (lf 1144031961552699420) (lf 96766553849992) (lf 96766553849992)) (node (lf 1597507) (lf 1080976068271931468) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234301610) (lf 8781325793804024987656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 99517145063557) (lf 138546787287070) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 85221546967052) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722499121) (lf 7969786154746709934100) (lf 62129722499121) (lf 62129722499121)) (lf 109964249595934)) (node (node (lf 8707709976289488486564) (lf 900818893063913516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564376776) (lf 90170355925028) (lf 14564376776) (lf 14564376776)) (node (lf 2089211) (lf 140749300088880) (lf 2089211) (lf 2089211)) (lf 112162266251299))) (node (node (node (lf 11342520455) (lf 918828887084204060) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974220062870) (lf 1135019268364009548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 17181925446) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 12080816260) (lf 138549740404766) (lf 12080816260) (lf 12080816260)) (node (lf 1026932878649893058) (lf 1144031961552781398) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127639725) (lf 1062924286098456584) (lf 139104127639725) (lf 139104127639725)) (lf 3342703)) (node (node (lf 127005338443943) (lf 1080958479844114476) (lf 127005338443943) (lf 127005338443943)) (node (lf 15973728398) (lf 1130511268139532302) (lf 15973728398) (lf 15973728398)) (node (lf 1153054011731837104) (lf 8707836062781040951318) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 107214062026798)) (node (node (lf 91277957943849737030778894) (lf 900814489111822380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728715) (lf 137999850012710) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 107757508804676) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 12214599747)))) (node (node (node (node (lf 1597587) (lf 13087014996) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 918833291707645998) (lf 11879702701) (lf 11879702701)) (node (lf 8523620447) (lf 1044931880975925296) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 118753162035270) (lf 3293443) (lf 3293443))) (node (node (lf 13758472331) (lf 131953475846172) (lf 13758472331) (lf 13758472331)) (node (lf 1400987) (lf 112162400632908) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 1261056275651919880) (lf 1135002771930857502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 48933703852101) (lf 85221278531592) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 140746884169740) (lf 69826438291503) (lf 69826438291503)) (lf 4496539676)) (node (node (lf 8560081976655523119240) (lf 109962437754952) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 1098968476817162276) (lf 138554908639412) (lf 138554908639412)) (lf 98967589773356))) (node (node (node (lf 13221568645) (lf 139651063988320) (lf 13221568645) (lf 13221568645)) (node (lf 1974449) (lf 8855337970971087274030) (lf 1974449) (lf 1974449)) (node (lf 106994141370981130044981282) (lf 972885282054144068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 140751984590928) (lf 3293453) (lf 3293453))) (node (node (lf 11745222795) (lf 112156629106716) (lf 11745222795) (lf 11745222795)) (node (lf 1564855) (lf 8855355999663247949896) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461640) (lf 7231754255613330292744) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359063)) (node (node (lf 417827) (lf 139650191573022) (lf 417827) (lf 417827)) (node (lf 118760746287240) (lf 140754333794312) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911023) (lf 972855590743834638) (lf 16040911023) (lf 16040911023)) (lf 13087014940)) (node (node (lf 59926672416781) (lf 138549740404832) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973401685) (lf 1130531059885998102) (lf 5973401685) (lf 5973401685)) (node (lf 1144050110474928310) (lf 140748629082150) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 100067235446819))) (node (node (node (lf 2617434119) (lf 139646432690204) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 9298239972726016966702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929278100447367282850) (lf 127553751547974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1153056760375722092) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 1135039055815114780) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 9372026965513663807564) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 792708305905909768) (lf 68726792478765) (lf 68726792478765)) (lf 3195235)) (node (node (lf 125906229502117) (lf 1144031961552699422) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 972862741059141644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107241) (lf 972858889278717972) (lf 132507192107241) (lf 132507192107241)) (lf 13086916638)) (node (node (lf 8707709976289488437388) (lf 98967590010924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 761939) (lf 1130531060825522212) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 1071953475720052784) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 117659824472099))) (node (node (node (lf 13490266249) (lf 1144008871808172060) (lf 13490266249) (lf 13490266249)) (node (lf 516139) (lf 131953475846228) (lf 516139) (lf 516139)) (node (lf 15906676933) (lf 138004279394384) (lf 15906676933) (lf 15906676933)) (lf 3522863)) (node (node (lf 5838725143) (lf 100067101212702) (lf 5838725143) (lf 5838725143)) (node (lf 1026932878448541828) (lf 1135039055815114848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091597) (lf 1044909887320621064) (lf 139104396091597) (lf 139104396091597)) (lf 3424633)) (node (node (lf 127005875364007) (lf 95668786692142) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 1130531059349127182) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395)) (lf 109964250382408)) (node (node (lf 131403384971431) (lf 8855355984270085161004) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 141304358953183) (lf 1071964470836248644) (lf 141304358953183) (lf 141304358953183)) (lf 139651064447102))))) (node (node (node (node (node (lf 1106053) (lf 1135017070347386952) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 1144008871808499756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 1071964470836330564) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476787339) (lf 95663149137948) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 1135024765922148438) (lf 1548467) (lf 1548467)) (node (lf 1892455) (lf 138005084799056) (lf 1892455) (lf 1892455)) (lf 3326259)) (node (node (lf 117659959222418) (lf 1080958476085461022) (lf 117659959222418) (lf 117659959222418)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 9076861008551869251592) (lf 130307497500845) (lf 130307497500845)) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 112162267005004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 1130485979774369812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566579) (lf 882795692287361060) (lf 8389566579) (lf 8389566579)) (lf 13087604820))) (node (node (node (lf 2483101701) (lf 117654187327555) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 1135006073821823022) (lf 16174686383) (lf 16174686383)) (node (lf 1827031) (lf 1130534360165761072) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1044953867785797702) (lf 3514795) (lf 3514795))) (node (node (lf 1171471) (lf 117659958689820) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 138550679928916) (lf 8389107741) (lf 8389107741)) (node (lf 1108016365787996326) (lf 140754334580840) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457353)) (node (node (lf 10478164980977407000588) (lf 117659824472094) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 1130522262853320712) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 1153051256375050252) (lf 132507192090799) (lf 132507192090799)) (lf 107214061027356)) (node (node (lf 3154485291) (lf 112161461108812) (lf 3154485291) (lf 3154485291)) (node (lf 103366625961301253300994070) (lf 1130534358286712852) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 1153018272770555942) (lf 140204310421719) (lf 140204310421719)) (lf 94568939421740))) (node (node (node (lf 13221666949) (lf 11274534940) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 9371864819434403758126) (lf 16308936883) (lf 16308936883)) (node (lf 1876131) (lf 1130533261996294212) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 1071986461069115472) (lf 3375389) (lf 3375389))) (node (node (lf 1171593) (lf 6443139100) (lf 1171593) (lf 1171593)) (node (lf 17114325167) (lf 963882476215369804) (lf 17114325167) (lf 17114325167)) (node (lf 1080992018976014504) (lf 8707529810309797806088) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440987)) (node (node (lf 1351717) (lf 112156629106718) (lf 1351717) (lf 1351717)) (node (lf 1679563) (lf 1130493675819008012) (lf 1679563) (lf 1679563)) (node (lf 62129856946257) (lf 1153052356020912142) (lf 62129856946257) (lf 62129856946257)) (lf 139651063988252)) (node (node (lf 95119232770189) (lf 810743601981407276) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288981) (lf 1130537656955863062) (lf 6510288981) (lf 6510288981)) (node (lf 958569) (lf 882802289357127728) (lf 958569) (lf 958569)) (lf 107214061436974))) (node (node (node (lf 11208302727) (lf 131952670539804) (lf 11208302727) (lf 11208302727)) (node (lf 105015642742935) (lf 139650192015486) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258149) (lf 138004682096710) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 1946329107) (lf 12080971806) (lf 1946329107) (lf 1946329107)) (node (lf 46734412161093) (lf 1144031961552699476) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792429613) (lf 7969876220142187741192) (lf 68726792429613) (lf 68726792429613)) (lf 3309929)) (node (node (lf 1368103) (lf 1144046255204073502) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 1071941932861472780) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363505) (lf 9076861015148939018260) (lf 141303419363505) (lf 141303419363505)) (lf 138546787147806)) (node (node (lf 61026049810447) (lf 100067101540396) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1153040263674527792) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 138550545711171)))) (node (node (node (node (lf 1138823) (lf 112161125564492) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 8389369933) (lf 1130511270421233712) (lf 8389369933) (lf 8389369933)) (node (lf 17249050865) (lf 8560262135479863541828) (lf 17249050865) (lf 17249050865))) (node (node (lf 24740957888523) (lf 1135002771930857500) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564851) (lf 139650057355360) (lf 1564851) (lf 1564851)) (node (lf 7986864231) (lf 1130531064315183192) (lf 7986864231) (lf 7986864231)) (lf 3350935)) (node (node (lf 188437) (lf 100067235446814) (lf 188437) (lf 188437)) (node (lf 40136939708425) (lf 738675560167014408) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 1153018271025725452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506557)) (node (node (lf 128104984289447) (lf 139650057699454) (lf 128104984289447) (lf 128104984289447)) (node (lf 64327403610181) (lf 1130511268542185492) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 972867685371658276) (lf 139104664576181) (lf 139104664576181)) (lf 131952670957680))) (node (node (node (lf 4630618117) (lf 1135024766928781398) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833321) (lf 100067235758126) (lf 132503030833321) (lf 132503030833321)) (node (lf 12986944728738600517712) (lf 1130538758212337712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 140753058463814) (lf 3211529) (lf 3211529))) (node (node (lf 1215988393071165446) (lf 139650191573020) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12685058221) (lf 1135024766056366166) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404873) (lf 1130538762238869612) (lf 132506789404873) (lf 132506789404873)) (lf 3244369)) (node (node (lf 10551816850382935736334) (lf 139650057355294) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333745161) (lf 1130533257969762312) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735727) (lf 792711605111881742) (lf 140203907735727) (lf 140203907735727)) (lf 112163272884252)) (node (node (lf 15772000427) (lf 11275075668) (lf 15772000427) (lf 15772000427)) (node (lf 999917878962176150) (lf 747682760361295894) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310323383) (lf 1153029267886997542) (lf 140204310323383) (lf 140204310323383)) (lf 94568939520044))) (node (node (node (lf 1006706695) (lf 12214059036) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 963865984212058158) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 140753461166160) (lf 3490077) (lf 3490077))) (node (node (lf 11879424137) (lf 117654187327516) (lf 11879424137) (lf 11879424137)) (node (lf 2105533) (lf 1144026463994544204) (lf 2105533) (lf 2105533)) (node (lf 15906726059) (lf 675614715594063880) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 99517413531813) (lf 117653516222494) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 8781325800401094754324) (lf 62129856716849) (lf 62129856716849)) (lf 107214061027358)) (node (node (lf 130304812884133) (lf 783720899605282860) (lf 130304812884133) (lf 130304812884133)) (node (lf 794713) (lf 792723704772952100) (lf 794713) (lf 794713)) (node (lf 1024123) (lf 972874282441424944) (lf 1024123) (lf 1024123)) (lf 1144021519413788718))) (node (node (node (lf 747680011046158471) (lf 98967589584924) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1107989974220161190) (lf 963882482523619404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564517) (lf 138005219033158) (lf 7852564517) (lf 7852564517)) (lf 3326247)) (node (node (lf 10000416900) (lf 117659019165726) (lf 10000416900) (lf 10000416900)) (node (lf 97926681115943859833552900) (lf 1144046255204073556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057873101) (lf 74772159971336) (lf 132507057873101) (lf 132507057873101)) (lf 3309933)) (node (node (lf 1324114368157466630) (lf 900814494748966956) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14899822734) (lf 1130538755796418572) (lf 14899822734) (lf 14899822734)) (node (lf 141303419314353) (lf 7969786155846221561878) (lf 141303419314353) (lf 141303419314353)) (lf 94569275613228)) (node (node (lf 91277957880799342247591950) (lf 1135007173199233068) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1827019) (lf 91269867552806) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9076861030542101807152) (lf 2089087) (lf 2089087)) (lf 112162400469027)))) (node (node (node (node (lf 1335435) (lf 1144026468625399884) (lf 1335435) (lf 1335435)) (node (lf 167133284016174) (lf 9372026947921477763116) (lf 167133284016174) (lf 167133284016174)) (node (lf 16913244364) (lf 138000521101360) (lf 16913244364) (lf 16913244364)) (node (lf 3195139) (lf 1153049061109858372) (lf 3195139) (lf 3195139))) (node (node (lf 42334217805837) (lf 12080283676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466539) (lf 1144024268729729096) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 140751985139800) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 5972860937) (lf 963865983540641822) (lf 5972860937) (lf 5972860937)) (node (lf 57730333745223) (lf 1130500272620437512) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 128104984289417) (lf 12215189600) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762089264516544363790356) (lf 137998642053140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754100) (lf 1044925280483409956) (lf 138554908754100) (lf 138554908754100)) (lf 139649252352126))) (node (node (node (lf 9463472261) (lf 138546787385411) (lf 9463472261) (lf 9463472261)) (node (lf 1450153) (lf 1135007173333450798) (lf 1450153) (lf 1450153)) (node (lf 1585320401323098192) (lf 138001863196740) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178765) (lf 1071975465952673872) (lf 3178765) (lf 3178765))) (node (node (lf 11745222791) (lf 1144024264971190300) (lf 11745222791) (lf 11745222791)) (node (lf 4228243487) (lf 139650191573088) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388457) (lf 1130538762775740532) (lf 132506789388457) (lf 132506789388457)) (lf 3391829)) (node (node (lf 303139) (lf 12214599710) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 972855590743752718) (lf 16040943791) (lf 16040943791)) (lf 117653516083228)) (node (node (lf 1417261) (lf 1135024765116842070) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 1130511268676403222) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 140748629000230) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 1080971124496269356))) (node (node (node (lf 1543626759) (lf 6442696732) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 1080959575597514798) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990851) (lf 16844980294) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 9076861061328427384936) (lf 3440927) (lf 3440927))) (node (node (lf 1204243) (lf 131948912312348) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 1135019264605683788) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 738665110377365512) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 125906229469349) (lf 139646433132574) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 137998105100300) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 9002893894868871446548) (lf 62129454063665) (lf 62129454063665)) (lf 112155286855710)) (node (node (lf 8707655931444491223180) (lf 918833291573428268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564376776) (lf 137999715713060) (lf 14564376776) (lf 14564376776)) (node (lf 2056435) (lf 972874282441506864) (lf 2056435) (lf 2056435)) (lf 112163273736268))) (node (node (node (lf 13490004103) (lf 963864884028997660) (lf 13490004103) (lf 13490004103)) (node (lf 516157) (lf 1144026467618766924) (lf 516157) (lf 516157)) (node (lf 15638241477) (lf 118757658394704) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 1237015) (lf 139649252048926) (lf 1237015) (lf 1237015)) (node (lf 918844288368394372) (lf 9298239994716249522262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307900154029) (lf 1071931485487415304) (lf 130307900154029) (lf 130307900154029)) (lf 3457393)) (node (node (lf 100616656707719) (lf 1144008874627416108) (lf 100616656707719) (lf 100616656707719)) (node (lf 130856783528078) (lf 85221681184782) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731804336) (lf 8781623039076013375510) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 12080971939)) (node (node (lf 131403519221927) (lf 8855337969871575646252) (lf 131403519221927) (lf 131403519221927)) (node (lf 2056403) (lf 972868789379727398) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 972885277557702724) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 13087719520)))) (node (node (node (node (lf 7158066364012550996100) (lf 131954482479188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 98967724130350) (lf 11879702697) (lf 11879702697)) (node (lf 6510338079) (lf 1130531061630828592) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 127550328799302) (lf 3350935) (lf 3350935))) (node (node (lf 11610988677) (lf 138550545711132) (lf 11610988677) (lf 11610988677)) (node (lf 2056363) (lf 1080976072969683020) (lf 2056363) (lf 2056363)) (node (lf 15638257831) (lf 1071984265065775208) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 237595) (lf 1144009971319816222) (lf 237595) (lf 237595)) (node (lf 57729796874309) (lf 137997836664840) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361578709332567834670) (lf 972854491232206860) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 13086474268)) (node (node (lf 1044928033423917192) (lf 109962437853256) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1107975676206120996) (lf 2023543) (lf 2023543)) (lf 100067101212707))) (node (node (node (lf 10000375941) (lf 1135039060579942512) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 918829987132964910) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 1062977062656868432) (lf 3162383) (lf 3162383))) (node (node (lf 11745222791) (lf 1080976068271767580) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 109957605916744) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461608) (lf 630578719320277000) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599)) (node (node (lf 1351843) (lf 1080973869248479262) (lf 1351843) (lf 1351843)) (node (lf 127556839309448) (lf 698139315498287116) (lf 127556839309448) (lf 127556839309448)) (node (lf 17114718383) (lf 1071934784022380558) (lf 17114718383) (lf 17114718383)) (lf 131954482479132)) (node (node (lf 59926403915789) (lf 139649252048992) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288983) (lf 1062934734277804054) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 1153040263003439142) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900815587817930787))) (node (node (node (lf 4764917767) (lf 12080971804) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675319459988) (lf 9372026949020989390894) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1876069) (lf 138004279394374) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 14161191059) (lf 1144046255204073500) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 9372081008709192351820) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 792708306576998408) (lf 68727060930637) (lf 68727060930637)) (lf 3260771)) (node (node (lf 125905692565637) (lf 131948912312350) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 1044920335097200652) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363565) (lf 1098959680724140052) (lf 141303419363565) (lf 141303419363565)) (lf 6442999838)) (node (node (lf 1433647) (lf 1080962878159061036) (lf 1433647) (lf 1433647)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323)) (node (lf 14020088513050675347516) (lf 140749300170800) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 12080930912))) (node (node (node (lf 900812293645844612) (lf 98967723819036) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1007679) (lf 138550545711188) (lf 1007679) (lf 1007679)) (node (lf 15906676901) (lf 129752774836304) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 118209782145171) (lf 918828887084204062) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027664485213765386246) (lf 1144046255204073568) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091565) (lf 140746615816200) (lf 139104396091565) (lf 139104396091565)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 1135002774884286510) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192777) (lf 1062934733740933134) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 747687703466000420) (lf 16577896691) (lf 16577896691)) (lf 112161460944931)) (node (node (lf 131403384971407) (lf 9298077842039919706156) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956932425629850) (lf 1062940781927301158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887647) (lf 140750642266180) (lf 141304358887647) (lf 141304358887647)) (lf 918844280247222307))))))
set_option maxRecDepth 524288 in
private def p26769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ec79282c3052e080a175cf731b0e00bc24f82d9098611cc6cc835b05d61a4c34b87010df61a7431d8f791b0206f404c80811f0f031c6944efb9df6199a7c2c28904053d6e7ad8d9a9ee7127c0c883371ee53e0e1fa83ac9ef70b7c0218f7a9f030d1c1b94f7f899613aa7b3cf6709893df6226844f003d3cbe16c8f2f1eca3d1e7a386a2892b12541804f7b86be0be27a9cf530cdd3de67638d9b0a3f124418041099b2e147c084426980aa0c02131c26304d20a827bbc4391dfd147e6c68f330872147a7bac14103093dce23b84c29ecf15bc6d04f6388ee3d727afc13900a63d9a0c3c2d700520bb2084cd970212061a7aec2df1eb904260848d8c8d2b126477f410980aa046c6ca8f5f00e618d434786a51ec6015408d8d951ebe01cc31787030d2a127c7af82d908e63db47798d8705d60d3c0848d9f0b8236746d085e51ee33ce428541099ee2044408a8d691aa20eac0844f7184d63d227b7c57f0bca164a7b6c5691b413dae23b82fa9e0b3c1434a4f6982723d9e24b816e830f36646c68f33030e365a7aec0471eb93d9609c849902dd3d8e7888d7e830f3d7c0c38d9f1ec3125477f41879ec235fc02a8f5f00e618d434786f5030e3d2228fcf5f1dfd061e24f814104d60eac0c281870b72063c0ef85ef1b0236842fd8d9b09961524248851e9ec301547aacf5f1eaa01ca7afc0210052361c16f84771ebb0ccc17d4f5b8ac636827acc1e102d93d5e3518f4702d93d5631a8f538d1e1a947884f51807e3b827a7c2d9092a0e7c1814ec783ee3b1a7a6c007002203ba7a5c3d91b291a7e74e869e9e9304446b44f478d9a19b278dc4a10bf63c6c7a2c4510a813cfe79f80729e870c047a0ceed0dc53cfe0128d5101ba00840774f3d83c605b279dc50d1e7311442c94f3785ae11b41c782ec9e6b18d434786a506013cce08d8d94876717ec6d042ff85b20bfa1d8c3b107da0eca798c4811ded39b616f8e6c9e5f12541d283028c671b34319427580ca01fa139c273051e09d2796c47509853b8e09b8ee29e57164c123851484bf04e412f40ad827207840b680ad1e5319ac320c6fb0c813a9e003810484bf123402e816e84b7097c143825a8b3b0b1c753410b87d20f941628602820f042c00881068b2f0d1c1b745158b3a110c2cb45118a2a11042884f278e1a19d637c86749e4b0b0c1364f2381ba0412790c43f08821502734c1f10ba239a2374c68f0dd116f6380869d0601052e09b802d037e052a2dcc5b9089616f26edcddb1bba15146ec46fd85061bf43824f1f828212940c34f1d857e3b6a78dc4a10bf616da78cc2df090a0bf278bc5b70b6a09ac1d74f15828606b400f4eff80aa3bfa789c01308b93c4624c830185b20c02787c2d900c20c0a786c24305413c2e02380ee9e130504251845c9e0f19f43164ef5862a3bd232fc0730cbe3c16381862e8d071bec3414f038cfa1b8a77dc7010cfd3bd677a8efb00e53c0677686aa9dff0b641808efd80e61a7477dc7010c593be61968313163d1bfe2c689888d731bfc35c4ef785be0cd401e82fa9deb04e4333816e9de70ccc25e4707893612fa37ec7150d1118a605386288c431c1c31086d10861188e31186fc9de3101c2ee46298e2218a40fa4eef85ae0baa776c7010d393bae1f583fd06c53ba609b814a8bbf173c2ef45dd8b9e1772773c2d708ca0c7c1754ee59d461982771c46700620532770c0dd01dd3b7e2ea84290b62180a76ec2a509d2178a76dc1ab0436082276cc2c10c093b5e1d486bf0cad3b5608f8431072604a22f5c4150bd503d62e985e90bd615fc23d845c81e303c400480f49da7011c17b4619800a186430b4ed1886617dc767c7130d9d190e37f86429d9b0b1c3034ecb88ee0bd2764c46702953b1e0a0849f031e060a762c24b05413b0e121826e9d83011c0794e439d8238cc2e28e429d83172c75fc5c31c75042606e81088c0f17543034b8385be04fc024801e8de31c043784b8197062e041ff4ebd9d721b9275dc48500920be234cc6cd0d313ae6381865e9d6f15fc2dd466581ba011412980f28c3f187c332408b824a022a75ac34706c53aae0a8801e8ca73aac3294eb38a2e0822315c6530c561b3c2194eb18baa061c25184a50c0d3abe25281849d5b05040c340e181c2040a755c7150d9d3aa674c84329d4f1754215853f0c093a9634b8ea38df618ea376c6fb0dd93a862bf85929d3f174c2f54e9d8e061a5235ec7150d793a6e32486d09d33399c36846bf8c461afa74bc21f05a53a5634c86cd0cc53a4e20a83689d230aac7404e8f8d2a1c0c3724e8d899a1432745c1ab04093a2624e84bc898f10fc2db44c5898a10fc2634e87886a1c3a37bc08d09ae3a02312c6250ded39de1518e769d0b1c4c3824e83828605141504e818356076273fc5d3056614242f64e6f8b9e39ba324c7090c9139f60a782af03a539ee17082e307fd39e61dd8385073139de20984e10bc539d61218e7383560abc1504e71823e104c0944e6f88261782736c48105f51b6e32e867d8e02199a314c6290cf9185630a86db087939a673485f69cd707c4734c7190cf31be433c46778e2a19da733c7090e0d399638a86529cc71c6c32cc6d90cb11c4e38a87128c9f02340ec4627855e075221bc43d0dc61c0436d44358c4e193a1edc43707b610d2730c4d5053a0ffa72fc34b06d9) (q (ReplayFast.packedGroup 6 0x35a2366c0491e311b2e0a08eb08d93176473046678a92199a363c0611e5d1b1609b8ec88d87173c76e42ef88ee3bca094c11f025104be090812e826b048409a4149826e05220a6c137029904ae08f812a825b047c0964127823e049a174c2d705d105a616b82ee826704840994131824204c209cc13902d10c0e16c830282db04e40b6416b827205aa2f9c5d10be517e62e885f88beb17442fa45f18ba217c2348c5cf1ced17862e785e0860b0b6418245e38b9e178a2fbc5d10bed196e348865a8ca31a4432846458d221912345c6d90d151aa636c86d68d1f1b6435442418d1e090231ac68f0c691876366861c8d471b34351463d8d9a18f2353c6f90d4d1a1e38486868ce31c24338468d8e2a1a3230dc6f30c3506a637d81a88d5f1bec35746398e0618e2309c7010c2510f6370843c8d671b7c21e43e38d960f8a358c6c707c51a3636183e28d171b241f146878d8a0f8a1c3c6b3070d1a16358838685071a3414146718d160a0a120c6870481186e3428240835319c40d440058c360012309c6130009187630e80049d97179423d8f3a9d771144286451f80b6147a73fc0611ec9052e235814a9cdf018478845eb8ba617aa6d0c2df1da5367e2ea8ed89b3b0b7c76540e38246038a2c1c5d70b0506d60a181b48c03175430046038baa180a302c5d50c09060e0a08182830305040c04165827e05920b1c13f02c5058609f816082ff05040bf42f785be0bda17ec2df05f913562ec84d48bd3174c2f445e78ba6179a2f6c5d30bd936661538e6e85f30b7c17c42f585be0bd26cbc06d1b2d0ece21583b29b2b0b1476f4d8d85be3aea6c0c4151cfd0bae14b829104dd02b61758d8d015a016c7c341dd803e11340c141d783ae0a240ee445f81a6066a056cd811b1a02b422f83071ded117e0568d8d0916172c6ca8ed11e82117c05685c70b860dd46ce8d9f1b42342c6cc4ed19da2363277dc47d1ef539d61618e749def0c5c7a5466f8d1e19ba768c0ad09160b64181839d07a536066c080d305d5117e17580ad08be119477b4ecd868e0d9a757c4270b2d1bd625086f49b3700f419a82749b2f05041358eae9b0f3d042564d7f87ea0ed266cc0cb06e10bae66c80ad05d60c6c6c646b78e121ada36ec2d90db90bb616b82ec82df04e40b742eb85d636326b4c1390a3e07a47ab4d2989163cd237ac5fb0b690bae66c805505d61bd434786351e7d342e23d8f6e8deb1a9405686e989160c0236ec3a106051a7609c8f3c8cff1234799461788ca12242a684ac8ad7122c7a144c98c6a1ba425643d58dd218d21d9c53f1d990dd62a984ac82e3107476840ad9b1a0f541ba8cd900ce35fc24c80651ad2013416c8d971eca19bc34786a502e23654056849d1ea905c61ea8065022635a2056c3d506ea33640328d69015a36046cb83b31b0e3d8c30b40ad9b1a0f541ba8cd900ce35fc24c813900c634a402680ad060e365c0cb84c50a8615942b58d9b1b3207a42658f6d02e10ece1ea837519b2019c6bf80651ad2363424c804d05b23d94337868f0d4a3d541ea804d1b1a0dd466c80671afe3d94337868f0dea1a940318d2903c212646cb84c908e6366433f8d9b0766110c16c8f590b6919fe26585490a4113261ea837519b201346c680671afe3d94337868f0dea19a438186dd00c634a40f084990272004c00a82d9015a0c1c6cb84bd099215ec2bf8d9d08da10f46d085630ad23d22264c54308ba13242908f5a86eb0f5400380151b1a02b41838d97061e3dac6c3437186e20fbc1ba463f8e0218fa333c1bd08d20d6c7bf42159df608521eacd8d015a0c1c6cb869d1b2a0c6466c8f6707aa35fc6ca8d970932018416c8667093a367c1cf8f690cde1a3c35283048ccf0f546bf8d95015a0c6466c830b1b0e365c23b83071b0212640308139097a3e3c69481e102da199c380867f1a153e3e0568d950632031c66c4f67832e3d9a7c6c03900fd3db62908f5d8cde1a3c37a4f59873a0c127aacd9f074a0c12685c5431b2e3db410a8d99037a342a6a8c42b1cf51a76056830707b10f5634e83d51b291a760568d9706320c2c66c8f731b0d0f566cb869d07aa367c6a884750b82367234ecd691b2e02b4183811119b2064434e4d519b2e127c05683070986064466c830f1b0e04547ae8d508d131c54344828287ab02b418383ab07a90bae6b4811119b102b605682eb1b2d342e0668d0a9def3bdc6c34f499b36132c6cc4f3382723d6231dc57f0b690bae79980651ad20bac0338065067201d431d4f339b1a3364799804d1e9201b47aa8d7e9f1711cc266855d0a1d3d4e21c83009e9f0e544c4469d80fe00e430bc10f1aa10bee0308f531ed10bae0898d9482130aac0e940ad821233640568d96830b0b7c17d40ad9b1a02b417583391b2a044c6b480cd1a16034c0638d811a52185c040805b0282127c0c2818304d6077c6cf8f891e9d0bae03f8039006e3544685810f1ad2034c0638d811a52016c17586178c2e35fa175c49f05d6117c26140ad8322065c6bf8d81015a35a4066869d1a1502b624c806105b23d9433780cd018e1a3c6858d290d4a020405680fd06053e2605886410d413de61fa83ef07591a767c386178932018409c82d903c202040b686690cde1c0c34786170d4a0c0c1ce8f23020a354406b802b000918ee6bf80d3018e360469481e11322) (ReplayFast.packedGroup 6 0x3f562338f368993122c18d802708ce1322763c1b50541134e26981b483ef085c0fb8e571d8e01b47cccf991af907de6a2805b1a0e3f547e1805b1a0e013c0fb8da31fb7009c03941f7842e07dc251805b1a0e06240c1806d1f413f5602d8d071a8a013c3168eed1fa93f6623380270c5e3f5e75c814c9fab38c418d86e88e13119c244854d0e123cda7e9c023009e01ca7e8c0551c613f3e7de8e529f9b121402481849f97008c0394fc78dce18cc0394e59804612242a584c9899201ca10bc2171cae016c6838e591f870cb47254f4f869e3bba7a1c05b00e6341a72cce591c61397612982fd0146059272cce59042e395c244805b1a0e01541808eff0d42008401380290d5e368c70c84851c96152c7a183809b0f12246c342179c623d3c72c8e311cba37bc10b8f871b81085e7e18e191cb238c4248805b1a0e085c6578cad00d63f1c6d18fc9804e3bfa7e3c0491f293f160238e6c9f873964718849100b6341c7cfc0291dfd3e560c68f948d3b124c34e42179a8a016c68382170052009470c8d671ec63e7a7e0c47509793efe238814c842f016c683804f1cba37bc7d78e5903ca18c43418e4b0a9e085a7d7c05b1a0e3ebc0394e5d9cba3ebe718805b1a0e0c641878fae9f5b11c47774fab8926008c7d54e5d9cb239740c78dc100b6341c0688d2500463eb40658d449f7711bc0a64e5d9f7639727dec05b0236341a7ddc30700b6341c0688d251f76396276fc4711dbd3eee7188fb98922008c77f4fb7848603821a4c34909a93ed612182709f67359c02d81151a0d3ec608a8d669f5f045470c8e531ec6359a7d6c49300a63eae0f48fa980e63c1c0b64ef389223bfa72ecef31cb93e9e1908e4a9f471a8c1804fa1822235f27cfc11b1ca53e760368f949f33016c0888d069ee703446f74f4f80b6341c796c3151c953c462ab83130959366e30986370131016e788805b019a3dca02dcf4f00b63d8c6cd8f2c9ee73494725805b1e9e0ce470c836506ae266c1848e309e5b3dcc6be4f119e9e06446e08f9f1e5a034c6f780591f323c427b9c10f1acd3d3e72b8f4f1c953c5e02c8f169e9f034c6f7805b0b8e396c7988e191e5a0c7c2ab8ed51f393cb67968e57091638c2796cf2d1f463702796c05b0672121c6578cad00ce3dcc0c88fa11c323e347968d6704b63d3c72d4fa3893238c27ccc0cd1f313cde01681b91dd13a961ce83048dbb120c0b14383807601fa13ac2af1d0101de051836480b70e0c6d18e531c62016c72b8317019a01dc0c58dc11f3e034c3528dee80ef3a941c18da30076349403b8163055e3e8a03bce531c62016c72b8317091601dc1c18da3007612142418e191cb600bc79b86931dda1b7413a8d7c9f473a940698e811ca638c402d8e57062e01dc1c18da3007637bc7d28dc11f463e7a7d2c06700fd3e8e0f0897a80b738c4729805b0622392a02dcf9f1c960e0c6d18195007611e403b8e3101a6033402d4fa1832a00ec0338f9480b7016c6f78d250102147c72c849b0982150c35581851c313a9603b8e310706368c01d8e5301a637bc06380cd1a8a392c692805b06223a9472b81951d9311e40b04ea58916155c18086ab0d4238643578ec91b1901de7188ea500fa01dc18383831b4600ec0698def195e32b419d8f951b821a947cfc0c71a893a9619b8f9f1cad1c2675c86e509590e0e0638e4b1a8a3a9472983cf0706016c718438387063e7c3848e569f3f172c7294709807a1c221c1c0d31bde0c1c19b8e310706395a752ce19006a11c472980d31bde031c0668d451c96349418e81b906ae02047524f9d819a34927cdc69b0c3e05327ccc0811a493c0e24d8f029f2f155c7254f95893e11e47c9cf750306058c73a81609f230a440ec4f8f890a05827c4c1cb02c119fe2138f8086d7123433f436586ca0f9c1b54f87893201840f1866e9ef714042b94f6f9d6a0d1c1f2836c840308047b5c4a31d591bee10086fa9dab3b546b446dd80be1b7275bc4a504d63ada7b3c6cf08613d961a7850a9dbb0af416946ab805e0d5c35546ad88621a1c36846ab87021ab43558e9d1dda3b727adc47d1eb30d7c17e451f80b6147c0f28f889eaf090c12a4f55894a060a780cf0106013d4e1f983fd06dd3d2e0f285209e93134c042c08503693d0e1a782fc9e8311a4040802f037a3a9604c8ea51ddd3cfe1aa8ee69deb3bd41c04f3d868e0d8279dc2c505413b4e23e82fc8cff19fc2ab8ed29b0f0c042a58d869e5f3bb47374f019e020e026b4c02f1ad13ca62bf86f49e3311b417640b182de3d1c1814005800a02c278bc0811e2307843804f038ac612f277bc49d0c75190621c8eee800b1904002469f8d3e0c0a77ac6af0d2d3bce2b784c497af2f545eb83fe9dbf0d5c7774edd9ea63bba76cc35713353b567478e609da73c0c7304ed19cc2119401986e51d3a0bb2764c34f07013ac61a683728cff016433f4e77891a05b2730c46509590e0e245855706023c041c14d899cde36167a38e7e9ad30d5c77346a580b61a92337c66f1cdd1c5623e82f887db0fb41fa836e8e1311dc0c247039cce1a42380c0b11e5205b2352ce6f09320784337c6a50cde05b237dc4a303051be637c8d8f0612362237cc31d06223612370c3e50dc11bce2658f6c8dc30f9c1b74497892e3bd236fc4091da91b662528f1686eb11841ba46d78922))) (q (q (ReplayFast.packedGroup 6 0x6e40de8bde8c6b18d40f281e1180518d61fe83f307d60fe45b981e317010566145829d03b20ff41f5815918422d3431a8367179e06fc3d18359182918d65a68c2105160a740ec83fd02460fac092813f170616f400f8369181a0d6c234802f18222ffc4008eef00fa1a6c58a863520292ffe186830f183a065458a45bd8246049464d415997fe0a2c14e81d920260ff41f58367024604940ac81bd0f4631841ac82df17062fcc62a801f015a1264030844702960be432e83070b790566091812516b2155480b8b4503761e8c63082df003e1164223844f08aa1dbc3da82f900fa056280bcb5516b2048c092813f1706007c5a88c6106121e0c409880100fa12ec19f4fa39e0e01ca64dc161027e111400f47a3824604943d187a5003d3186630835906aa2d42630cb5906b630e25ffc28b053a07648098123024a2ffc64d801f1f463114630849916c604fc5ef81b90ede00b4223901705f20c1c77f807d1659405e1fe83eb06cd3e8e145829d03b204fc5ef8b6303720ff41f582e506d2405c3d14c9b85160a740ec901316c60ff41f582df06d2311464d901917bd326e5ff8c6109320b7c622802f088a05847d18c9b032a2cb480dc30f1dfd3e8e5ff8c6100c2126416f8c45061a11947d184990dce3c4463f501387fa048c1f581250282007c16f844506d2404c5b18c4518c200bc80d8bdf02c2062c0c68b2d19360c9c80ec48b1dfd406e16f8c45203306e43d2901786ae31fa80ac05500e5404e1f583fd05be0da480983eb07fa0b7c1b481bb0f4a40545a8835516b12d7608d8b5ca02b0b7c80a5013888a0b7c80981bd0f4a40561ad83591871404e0918b4502c2062c582811501de2cfa808c1bb1689403e01d8045160a045459f500d81fa04c2805c0970255056625d819d027e007c0ac845c89f313bc27c845c89a3176426883fea0130f641d8416584a60592803c1b10411401616f82e106c1400e2c7859108b9400674d84309fff04d47fbc6530861088e1118ff686ef1c4c73282bb1faa04d428b80a706ed3ff62138d7f06ed3fee7018cfd061e387a682c321063e34127fcce0d19da0cb470b4ff782e6081a7fac0b906e105962418164841714fc103c20b0522081a7f9c0bb0a6208a41044ff189fa0d827f7c17304e53f9e2978fe69fdb05cc7f5c2eb04093fa623c81649fcf0b1c3024fe5847a089451e4fe3894a06027f0c38b01c53f7e1568e9e9fbb01ac0bf4fd78a323f5615d84250bed3f4e23f81609caf039472b4f4588963d127e8c40f0bc53ace0538eb29f9f10ac6cf4fc98cb219ea7e1c3c50731070e0d3821103851b0e20786c2877714c405d837287530e141dd83a89f7f1ae41cc4fbd869a02d40454fb38bca075a78cc17b1e4913c627d84f108b910862108f189f63133423d850a9f5f1c446a24f9d813e3e727d3c1ab043a02ec29f82c704113e860a782549f3f14642fb4f9d8136007a7ccc22d029e06627b9c24304b13d0e1f783668d1f167c07b827286bb1a3c1ae4f3589460602796c7130bed3c9e32886ba9e3316942fa4f01854e104c26b85e29cdb053c72d8e5d8bca075272dc14f04ad395e2c282589ca701ac00f4e4b81763c72718c4e10d223c9c0e04e1985720aec4884dc19cc604d26d1c29703a935f614881d49ad7102c2c685e09a8b16346cc468f8d1e1c3a692c1d3035e142a38ac0470e29333e07b859f04e1332e483809710b101760b9820280a3014402e806100be332a02ec05119b60174667405180a2014c02a8d6a9a0f11c479b41f788f200ec0b0405b9afa349402d8d0703ee008401380291b46386423c818483ef07dc718805b1a0e392c18a8d4500e507de718805b1a0e392c18a8d451a4a07dc317862d1d723bb473783011b8210e40c68da3004e05326becd251afa0ccc7e74def893205b26bec05b1a0e38640148d2503ee0c1c6a28e3100e63bfc317843909323ae46e0818d029a368a6b3c65f1e6d351602d8fd11a0d349602d8d071fa238c402d8d071afa00840148e19004a359c0118d251a8a368c2428e570b8e37ba6bec05b1a0e395c18d848b1e6a3d0a100c06b0401351602d8d071cae38c418d848b1f9132be013865f1fa91bee24d8563097d07de02d8d0703ee3cb471841f783ee38c210bc3951e3102c61ce80b083ef085c0fb86a51b123702352c06b0df507de352805b1a0e351402781f71c3200a4039862f1d723ecc65780451f7e368a657c05b1a0e3ecc0888ee11af91a960fb8e1900b63e9c68341f79f66016c6838d45009e3ef47298f631cae07dc6d180271fb23e620fbc1f71b823ecc0238caf1a4a351424281851c620c1c3528f729bdf397472d4caf995e395c7d980471bde39b472d846300b6341c6a28023009e06142428da31e0218bc7cccfc300e53c0602d8d0700463f5a6f7c1f71b82016c6838caf1cae12346a283071fa618b433e804f02dd32be02d8d0700463ecc0fb8dc11ec6394c718849906323bfa656c04102c107de02d8d071f42016c68381f71bde32b46d180271e02395c6a2804f1f5e18bc75c811b022a394c6b38f631c323d442388f371a4932b602d8d071e02395c6578cad031a3e647ce80451f613e5e022848304a6058a780ce3103ee37bc6a28f9f1c323e5c7804f9f8916016c683831b1f3d3c0602d8d07009e13246d1848b06361b341a78f011c95) (ReplayFast.packedGroup 6 0xd146108b4d06d2303408b8049179e06fc01e8b150042052c33086631d4618cc2758c1d182a0d641968099000601ca275c33307fa0fac1b38d9c822f011c5c5803d022e2c521b4c345169a30840ac8369037e13ac5e74117822e30621b4c34502b20da4275c03b008a2c5408a8b8a86d30fac1fe82e506d20d145a68c2106b611a40ac802105160a740ec84eb162a2f3c1ad84690296198c34c8eef06423052275cbcf004200e45c58ee90cc61a644fe8168868b0d140ac84eb165a00ec145829d03b214746228b63170231fc1f583fd06d20d5c4ba44eb868a056428e8c4500422d8c31c8bdf008a13aa31ccd070cc61a6431c8edf18fd18e61908c7e8a3b00f40238b2d09d704545d0434582b20a2c14e81d90a3a18e41a2807b07d600f401c83fd06d22dc40de84eb06b627cc4fc89fd17320c745ca49fd81da21d2275c03d037a30f463089f3079227e21a2c63905160a740ec815909d614741a28b708f3b020404c4345964a06f4145829d03b20ff41f58367164215541ac89fd0f3a2e241728c8306892e2643a8b19008e2e24585479d93e60c4458e463985160a740ec815909d614745b881bd00420ff41f58be506ce2c842aa835913fa18e43ce8b1918b227cc58e83131652320e2b18b3a98b311ac1998b29163a122c7888ebd029518e60de83590aaa11a462c83070c7131664f9830916392f965b883fd07d600f41b4803d037a31844ba4ba590ea2e2607689f892eb00e401d828b053225d25b8c3fd05160fac14c8b05007a00ec01c8369170231844bac25513ad18e677a8eee8a3b14745aa851d02b218e418a8b588c73008402a80730c5e3a7475c8975168a11ac31c49758042048c0928b8316a211a46308eee8c732e047748b448a3b18e44ba863907fa0fac1b3851d02b20a2c14e81d918aa06f40388b8913e62dc419f4b89865a31725b8c04710ea27e437dc0ed172118e61fe83eb06ce14740de807109d60564145829d03b218e443a88ff01aa029c37d8555062a27f44f9834313f20edc4fd840d083e3ffc15b82bb139614bc50046fb80aa01c4091812518f6154c264831b015a27cc5c1833e8c7301541ac8c6118f601242a984c9015914760de84eb02b20084145829d03b20ff41f582990a3a051c09b846b1e6e197431c83670df60b6402a8d67061e0c5461c804704ba2e5443789d70122039c30946fb8c72126c0108b710df6158c6384b7188d63cdc3308ea3037a359c001809912eb0d6462a46fb87d60a2c2f6846b1e6e198c34c81bd00420a740ec8c690df60ff41f582ef06d230d41ad81690b1a27fa37dcc69028e0a2c14c8c59064a30d4023825d17220e4c4ec463988d63cdc3308ea3037a008431c80990006359c18384751e06322c18a8c708c7311ac010835918c218e41838d6700aa315231cc34f1b3914760de815905160a740ec83fd02460fac092851d0c721bec5c1804502aa0da44eb835b20211bee03881988d073c140394639837a13ac145829d03b218e45f2856312ea1554056463989d60a2c14e81d907fa048c1f58125170611e41b481bd0d0514760de84eb02b20a2c14e81d907fa048c1f581250a3a18e45c1847906d21a0e4b886fb06b6314231cc6a50c7114760ac818d0a3a18c435780ad17aa15541ac8315070118e65b88081037a008428e862f0c7202641ad868292d70d6c7a046ef8dde1a6477744eb853a0a4c27580bb04111a0675c86808f3b1e74024803d161d1e7658c803b17a51b2608a8b908d072f4c0238115171113ae64d8c8309d62c3c145829d03b205645d285491702147431882198d0608622bdc41f1ffd147601083fd07e60fac1fc851d00e601545eb451d822a2e240238bd3061e2f52275c46b0a3a320c145829d03b2056464d8ba50a92132c5c0814b0cc21bb4275835916421474145829d03b2056464d8ba509962e042a4846b0296198437684eb06b231840ac8047022a2e5228ecc8305160a740ec815919362e942a48b8107d60fcc1fe83f90d9200845a28b0508d63ba432e867d12d614745a480530d3914762658549168a11ac0108ee91d721b9432e8137001600341458299201e2d7c24f8ead0a3a2d4416b879d0c2a15ec22e8475096e095c4ef479d89222d5228ecb45026e002c006828b0532011c23b825508ba15ec3ce89c70c2a123c28e8b6d0b52278a807c489095a0c6c5aa496b85160a740ec896b12ea404c5a44c8385160a740ec815919362e945c08c83168a11ac01e8549099600848078ee899070fac1fe8159007a0da4145829d03b2326c5d2854909962e04641846b0296403e33086ed18c213aa641c03d17a60d6c03c8970974b2e045f1846b16ce052c3318699190600f40238b31022a2e92641cb6700420ff41f5836918920d6c43a8eef02d2320c598803901da2e92641c3211905326e0ac828b053a07641fe812307d604945c18369193631245b3835b037a25c40aa89d69cb3127c0c14c9b87d60ff4092812317060da40ac803b00420a2c14e81d91936403c2a481bd1cb20d6c2348667139627f437781e30d323bbc8098b1106422fca809c183093e15ca72cc1bd163225ac5f58183093e30d462080550636118472c8c3892d7078c4b54c9b808a00ec0928123170605548078c9b1632404608a8b8c993706f41ad89d697ff0ff41f9836c97032e048088b629703)) (q (ReplayFast.packedGroup 6 0x50422a87a10976143430c802317de31c402985e51ace11bc634464185160a740a381d30096011c179887313ea1bec30cc02300aa2dca28ec123024a1dbc4b8877112de1474775415980961224174800307fa0a7414583f307d60fe40ac81d317ae015401184731f7201cc5f1862d0aba3e2c776880082b3023c011804b0006122417483fd02460fac0928b8306c6186461a8641031a2fbc02980730c5e18b474e867d1dde3da423681588c830494091813f12e21e0c00f815b130d186601180551dfa015409281231706008c025848905d201cc3178e9d0c82063430c464181aa0ff41f98e6f060210e41b68eef0d4a2faa30cce6f060219045f5443b8a9e0e02047c7ff0c5a3bb433e862f009606e40db80230006122417484730c32023c7dc843b17c615747c588019dd61ed47378bcc8f6b0b7c24d8123024a050400f82f3097910ee0db83fd02460fcc1f5812517060d8c074cf8b06d9023e74e81b9036e0ff409183eb024a2f545c18363186a3e2c16b8eef18ca10ec236869d18d22fbc3da818d1722218404780e88c33012c244861905d11ffe02581b9036e12241748fcb0c3301540298bef17aa06342de80450d910ba61fe812307d604945af8b2918f63174011831505b201545c089f303722f6c09f8b8306c60cfc62088b10ffe2004047801f008a2e74074862f00e503a674e861901d20ba24f9cb5f165231ec62e8b81062a0ff409183eb024a2e245ed813f17060d8c19f89f31002007c0ad8a689713015418a802316e52e0602a83150046048c092835718822e0c5ed8b739eee359a58ac32116292dc60888b42966301cc783869c962b341c74a8ede957b04545ce49fd9692300c5f7851f16e527e6011802916a10266772809893ef009c0118b448f6b01140b24709860e1c24187863918b91c261838c410c73126c25e4489891218e45908313163918e631c84888d571aac193832d18711aae590831f1631086610c86608c730cb418d8c548913012c24486ab16b2155c31c46ab809612242e584a90246049401186ab17061ed419f855718ee3154245805500e618b47768345073a0f5a355c04b09121aac25483fd07e60fac1fc8bd7195e1c24029804f18ca2fbc5bb81a30d49132661a84c917a51ed601184a907fa048c1f5812517060d8c19f87b512eb407461a47b5804625d462a848b00aa1ed24bac13f024604941ab88011336007c0aa8a688c73048c0928b550c72122c02a8b8316a200a43dacfc71cc11aae011901c8c732d145aa84c980aa1322244c6ab16621224025854d0c722c645828ed51641147e040851e8d57000c59d855f0c722c6458284a900960ff41f58b2106c6155c1ab833f157918e6582804b00060a74091828b024a2e0c0e98b0f03721c2459884cd0c72157c59d463988fa0b7c09181250a1e2c842ab89f70f6a1476179801e8723157c286434580aa0c0a19ac4cd1e1105666368c711a1631a2025c04b183a172c0258c1d02b20cd41a28b15065a30521a2c03d181a0c7c60a4335809630740ac836900422d3419a803d007630345e78c151f3635a219ac04b183a05640108b4d162a0cd41a2807286d311942338c0d00922f3a1a2c62f1d723a741a28c0d1ad230521a2c049008e2f3c7718b8a866b0154608415982b230620c2c12301dd0566001804b183a04940918159003e111c22a828b053a04fc0e9814117d212341a28335060e061219acc1d027e2f3c0a08be9169a00b419a8b1500a63f640394335827e050419a819b0ef50d1660a8b4d07fa0fac6068363063e3b542a1850e82b330540258c1d169a000c1fe83eb05be11142298c0d06c605642a1850b186217942e38c2882b335a434b86af06ae0c7c1c0404b969a000c1fe812307d60494239804b0722056400f82df181a304460a836306ae0c24400834518320ce458a80550a3a12ec1b4451d88a611cc14e828b0a1e074c16f8c0d18220c2425f818d1b122fa21a2c2df181a114c2398c310ad2142c2f28c29071e202a0acc34518320a2c14e813f03a61154025800308e60ff41f5851d06c60564287451d866606121a2cb4d027e2f3c016828b053a074c22a804b000611cc1a28639060e12ec2878eeb066e304458a80550a3a18b40394639827e0a2c14e81d308aa11cc0ac850f030a3baa1a2cc11068a0c4460a4345868a2c545a6813f05160a740e983fd07d61dbc390877b012e0cdc1b187808a3b05045f484eb8cfa39fa1a2cb4d027e2f3c016814117d2012c1c8800300a60d1418380730c5a3bb47378c108723048c0928f7c86d31aac2a184be822f1124289404b8096045c58a811b1831045e08b8c0d0096306401c8b8b07222d3460a8eeb06ae01e44d2404b822e30340108b4d0096121c608901b162a0ce460a8eeb06ae0c2403c899a8097045c6068003169a0a74145804b0072011458a81d306d21474612436988e60ff41f5855d099a0d8c287404b822e30340018473169a0da42ae84cd09d60ce460a8eeb00960d5c287815b02a2261a1b4c117181a2d34612836900762c5428ecc1506423ee46084369822e000c239804b067212f40ac8002822f000c239803d008e045c199836902b212f2275c4730aba12f21b4cb8b162a121c24f8be91822014c0868bb306d20e7473f866d0d460c121b4c12302090d1623984c102b315a4618400382b2) (ReplayFast.packedGroup 6 0x1b141a841858cbe19020acc061030902fe03086d6809b03340cc4025806a11c4774402180060084012830702b10096362825f004a012c62a8293009a004c00a8003004211cc5aa802300e618b433e8f5300d62fbc34e8c65099a157424d850b017e1172149c34f00960134012825f0042000c5aa802300e618b4318867d0d5e0a4c24d8f5300d62fbc638851d1ed231b2149c43b18c9009601082930046009436289f9167e3d8c5ae42938d8a0a4a174c0151e250a4e001802108e6012c00a801305d213342ae849b08ba0e0405fc0bf099a0a2c1f582930bf603d21c0c04b0006008431982e91ea601a40358473099a157402a80730c5a3bb428580550d2a0bfc7758baf07420ccc5fb42e980aa01cc316867d0096097c17484c900da3bfc24883808c670084001815982b22ffa264c7ff0c6a37ba174c04b00d61a5417440bf87fa0fcc05f854084bf00840018c110992097c3638c250d8a012c319866e8d8f000c12f8c1109923bca12fc02304be2d32362c3fd07e61aae061836e8cdf3d846164633893630c428ec3fd07e625c405fc0bf06dd132618a8c1487f3030c02543698176080a174cef31805061624c866e804301c4001818500420c1c77d86ab0042061400183071df631041908c7a82cb04fc020801e804300840c28165188200a4001812518ba01541748bdb03a20104052834f0a390ba602a82e9007e2af2174c165188211c4014812500e60ba431781b71d3a3d3c05241658006013e23e80431eb100860c2800317fe13341b4804f004200a401380250c66155c1fc835f09922e340e881650b8e312a1fcc12507f118ce00181250d8e0fe605281d11da62f4a027c04f203a3152027c63307f218bc0398055009e030c5bb43f980060ff41f983eb07f2049474e8eb90d9225d4773834f014a06dc0e886c5203a2f5a364cf5b000518ce020803f008618cc317807300aa1b22319ceb90c662f4c373c467029918ce75c8465203a05345ea43698006049460880550916097c039862f0c663a7475c86e710e622c40528043007e0da46068b8b095a085c2a18c291d961e82458c34f06be30547738c0c90e7000c0db81d10d8a2f3a12fc12504bd1b1e1af8c3884bf00840148027181a2f3c1af81d1014906160258f5300d60614439825f16922fbc7dc8c0284bf012c7a9806b030a21cc12f806913ea1234025804d00e618b433e8e770d8e078c77f8c108d8f012c034838182222f0a12fc04b009a30745af8bfb193e008c598418580963d4c0358873030a31745af8bfb00461a520c2c87300960134003825f0cda18cc0398023004a061459f425f9ea622c443989f700061334025806900d60134009801505160fac12f848b1dfe0c044fc80230d4211f45a68b590d8e1abc2ab84a112e203d47b2838084bf3d4c025806900d62fbc12f8bb893ef02dc02546c796be2d0c5a48b6d06361b1a458c04b1ea601a445889f580462dc2458c04b1ea601ac001855f18e227d4458869517f50a4e1f9829305320fe42c185e50c0527d6245831b1dfd27ce2328eee92e313342fd855f0a8121ce439831b11630c5463d487398ba0cb462a48019d52178a3ffc9fd17d11e8e02087a28f6b127c25f47a780920e4a3d1c47f03a205823d0c28b07d61444287847b0bd1197e0318f528c8303340254393839a3f4a174c471006a197c774400387fa0fcc1b7800301862d8a001c641165a0ba45bf808d000601a41c940038196000a320c2e916fe02343204771863e3b52384c67d02dd1c060f484930e0104e633e81388df7109409a464180c6032400145bd808a16f231cc4610959186620982a70bc5122618a8fb8872704445df435180960ba405c8b08842b078c10a869c85d3029c7a940e986a21a32025c04b07fa0fcc047c0c706dd012e0478b2118aa01541c9804b16b2122417483fd07e60db41b780e90d2a2fcc30c8b73015903a6025848905d2000c1838158811f000c025848905d211cc1fe829d02460a2c1f98125011e0d3c074839306da0dbc2ae8f8b03a62e0c38486190c720d5c61a869517d518e65aa869516910e4e091812513ee2e0c4fc40e9811e0d3c025848905d2000c1fe829d02460a2c1f98125160a0d5c58c8b8303a603a2047c00300961224174847307fa048c1f983eb024a023c5828b1d07262c3c5c18363163200bc1848bff099a1574285836f1676179459a846d1dde1a4c7768e6f162218660c686a487270a2c14e814703a6023c025800309120ba4091839316162ffc7c58f0b1dd50e4e1fe83f306da0a2c14e814703a62c1402581b900061224174847302460494266855d09363e2c2868eeb0f6a0b7c30c833305e62c9400f87a707262cec2f28b348c330664260415988e61862047c003009612241748473011e0c1c18a815918ca18662ae863882b30ff41f9851706d9023e025848905d2023c5aa8055024604940ac8b45170627e45a8851d80e618bc74e8f771ddd056602a800308e6012c14e828b028e009c0e980730c5e18b43188e9d1dda1abc7d68b5108762d9c2ae8f8b0f6a39bc5a4408f80961224174800307fa0a7414583eb004605640a38b1503a6023c1b18c351f163ee4624408f811e012c0ac828b053a051c0e9851d0c821e8c0238ba50c322e42320c2df05160a740a381d30096000c24482e908e6048c0928641003e)))) (q (q (ReplayFast.packedGroup 6 0x306609f814103350a06140823f1f85083628b820c974b0afc74b49f5858a306227ec41509fa3b320e1c1c3174a27d27e3c17300ba081c789c2971e25088e1618173043e088c32c871b12ea3f542cf85171fd5088e10f82bb084a1bec09980a701ee088c02e4b8d826203dc7f787ff0bf62e32111c2970ffd07fe2988222810f07fc0434fc384de3ee60b381ec9f5f09841014fad84920a827d5c1d5008211e40b1427d9cca1c4c5f5829717c907ce0d586f70e2e19545f241ef83e609f40f74f9f88f2075a7cdc5470bc53e3e26b836483d70adc0f546f7854e104c3248e670ded2f9615d8be48def18c437b85e29f1719240944f89844e0afc16946dd83b2075402086dc8a77010401f82548a6b14d429d4f818976068a7bec2b10f6617b27bbcee11e813dd6158800d20063dc612c804504ad3dae01c81989ecb182c2ce4f63884a0aec09946fb85761bea7b0c03d06c90f461e883cb157d3d6e2988f8095ab13a456a4f59868e14fc1b94c25884e30927a7c517014e081a7a2c4a50b753c4e2fd8f1280d305ec78c8069040d3d0e21486069b833f5415d84251b813d0612a8edf02c13cce23f850c9d533aa42fb4f1f8bf60a84789c1fd04dd3c4629b853d08b93c1e06e82589dfb11cc25f8ef5889214325b9c5d716e5134e104820309463dd2043c08709a53bae1e58ae09dcf12ec2bb44c78afe131c2c9438b87160ffa0f5ce650cee04bc0f580f702ce09b273cc58501ca39e2407c80f1022007a656cedf195a0952601c58518052fae21282bb17d53b8e3828d6a97d739943898bea9dbf095424182589daf167c1da4ed58906164a769ce6516291ece12b847f0f653b2e1528d6a9d8f066c0d180671d59037e12b8259008a037c0774ebd88421c6c32c86c69cd7146415c8e6b16313ade20680ed07960e6a759c0ed18a9368e3058da31f9d3aa621a871a9d2b0b0430682d29cef059c0cc4e71856e0ae44b14e6385822ffa044c3fb01120d2c7634bff8c1a2ffa638c49b18e1396e1c286c988461b226d1c5331b45395e20680ed025131760a38c5c9afb35f41694e5381da39e2718c00d1bdf00740774da38a72400a6cec2af0b2214142f34bf3884a0aec121826f1906167c07b8bf29b0f0a9c7384ccf89ae1772657c49f0345327e2788b7f96fe11725f7c2bb084a2fbc7ea4c9b8b4a2aaa645c30d19dd30a615d8c289907090c136451d854e104c28e4baf975e18c263fc56306e131ee258845c98e312743034c6d9cce3662634c42706d9319614b81d296ef109c5bb4c618a2e0dc262ec0e504a9316624e85b698ab0a9c73886511f5d312e15c842098931c3c21a8872988b35ec0888d02988312847a285b68bf3167c2fc4c298356080c74580a70a2e30a437d463582ba18d261ece63163130c60338f1e985b019c7b54c299cc63f52610cf351841103e20783590bc530961f683ae98433f741b84c1d848a037412a4c198b62181a5fbc51717ed30560a7822f03ad304628081d696ef2ddc1d74c0d869614cc26a4c03828e095a5ffc52d179d2fee27e85ea97ef029c7c0465f851e0a5c32f4bf392ea2fbe731813297d725d4667813297d305145aa4be59faa3acc37d4be387ca3d0a5efc28f04a92f6e2ec81af05412f5e28b80a70cfd2f5628b857297a713840d381c0979f10ac3024bcd8b0a2c425e1c4130bc52efe11f86889773048c1228e729767104c1538129175f3a1c6cc4ba58cea19325d0c59304ad2e760ed856d03a52e660368182972b164c12c4b918cee191a5c6c2970409093e1578297049e074a5c5c2970512095a5c4caab01fa24da41ac2470b051ece12b8259008a05823d7c7af0f661172419c833106a11724fdc4e113f52e06207841311792dfe1a584d496ab091400f45af8b5e2d525bbc3f506d92dce12382a096e30b7c19d4b45888610fc2dd425d968a09725b6c6ed0cc12d9e1508e83035e11725b1c2e106d92d7e0ae81d696bb021c0da4b5982b6075a29dc53b08b92d562d4845c96a33e540eb4b4d80823e225a4c4df1fa1055e0ab81a2968b0a5c0ed4b43899e0a8259fc5250a52117259dc14f034514ae21383728a4f149c295845c966b0a9c71841718ba205c2176c30d05d9097e189825e8e0301643804639891a18e2598c4031f852cb61898d869653122c788436b863e0daa592c0591f552c6615c8f9e962b108c8064b11855e396a587c03102912c2e0348104961300b476f4b0580b23cca342c2dd0d090e1e16e8386848304f4120461b827a186a0d4c13b03512af615189f492eb10944ba4631854e18c24b8c4a112e1085e019821694d3019479149fd87563ada1a8c48106a127e60248f8e83ef06540fb49f7880a0df421949f58822402a4bac2bb0be922c615384130c92399c0948e571b3121ce20580ed054e04a23ffc1731e49197e122865e8f4318346cf46d78836102421846c99dae04ca363c42301fa04ca362c41f0ba210cc0b886cf0a2e399478e80a702691a7e1a384150a120d9a34ac4310cdf3b3c2fa405d8586017232fc2050412020c7294635855e368c12b4633855e053c6d18e5a8c63104c095451d8256194438885e2899314242f543818c5604d2176c48b005211941e583c30d3e0bb21a8c04705f90596091812502c90a4e23d8f7084bf01846c341858f8214fc404416b83c605aa010c1850042) (q (ReplayFast.packedGroup 6 0x10c11a8b3b055e18340ad8b9d17163a845d0818305d62dda044c4750c69010e3078042810f100c03740438112159c2b180430342055c17880870402090c05c80a70ace1494298855f0a2e183415482bd0186012c1508b7307d23c247669043079e0bda1d6c6d907590bde17b87cf20561db217bc06f05760ae43a742f18112159c06a80430ac6068c0aa8157209614c47a4855f05520b2c17880a50dc2165c80283f316fd0bc600c812516fd01be20e8f2d0861010e15480890ace14c42b1860d059601bc02180a70172021c061804b06860bc41a883b704863ffa021c06f0112159c2b180d506860cfc02182f708b2029217bc34d06de109c1e9406f85960aa404485310c1a01bc05386a5079e411484a905911d210c4121909117e61b4445888f481434254849899880df0224298856701aa3d2416582a90abe1b8417b809d0142165c80283f107e6109c150902f04863cd4083806e85ef02242b185170c1a410c1e7909508621b3c38983d91b4234044758fd51345022666c8088822f0f3c4744089a0f20bdc26b80210ad20dc405a80b90176183c154860d01860b2c741808909de3dbc5ae82df16e640bc27c804700922e8412d4089a0f2135c01080a72086045c0d08b0b084e0f3c1b688e904860222585c1a1014e0f3c5858c8311d1045e08b84d70042060c756815704862d0c2894b77879e3ffa17bc371205a0bdc0618ecc88fb095c7e2825485ef0dc40618371017202ec154847d00960b2c17b842716ee0db47db808885ef183c821907905960aa41b880b9009615cc05a80bb014e183484383cf08621b44733909b096212dc840819902aa0bdc22b90290b6a3b0c76942f7a10e410c21886d11cce19243678e65014e0bdc8178b5d08a22e542da80e505d63b4c832907f206542060c68ead04860a8412b82551dee420284dc0a70552396484c8b0b9616037400482451e8142661e78c831ffd422e15285e096c7101c204874288fb2d8c2b4860f08f93ffe82288e9a12a416447482bb1ffd11f61ec83d3067e31a41a3847c96c70dc406182a90ae60dc405c80bb00960b2c1ec83d3095e12d42138c6916c6422a84bc2a30255425620e841f11ed424e47484311d9e3f52391c7950c621c8a848c86b17e6211a007c00f000e02920eec14103b9423e1e28852a11b030c1b8508b85ee0222844c7330b1a1d0a843c41d083e106c4ae4cdf9b8e337c1878dcc88b33abc1e942f18a4a14a45b983d908b20bc21a8c3d9067e1b341a88254a10b090c1388f2904b1420e74386c2a1030a441758fb520e301b4791506f8c9218c404682af03b20a5c458464f916218c414b864ea0c340fc2614f39884e0eba23ec47d0d9a0bf479c906085ef051417b4b7f96e62cfa17bc297048e2dfa12ec25d05ed327e22e81af193d34068378ce720e2340283fc2a3025119be33784329e5b3cb4367507d851e0a1412b5073827e41ca178c33f05be0bc422e507b8d9a0cfa83cc3f107f60db283bc13f02862e7283ac8b10da141be8378e0f061e389a839c14303a941c61868cf0a0df0c6c1938df6a0db10142018a3ea0d711fc289506989ae0082832d06511461b0c4565067868e40b41b34fdd9fba3d547da506590921bec43e4da19b1a0bd46d0848104b53ce623d8f390a25418e23a847904ad4186023825aa0bf0f1c1e08ae4a0bb3a642f0505b8812101420188b884bb012412e4695883a1a5421882b90da228dc4588880a0b3260481588f6a0af107c7ff82b71471415615890030bd940b61f2902ca0a7107434a5051882a0d82827c0ef1e813cae795825a9da7107c2bd843105761b3c7698ab0a09b0adc81b504b827e05040cf503f827e40fa315c41f0c5604c229dc53b01494126050801ea08f090c162826ca08b101c2048868822f10fc08b4ff7883e3fdc0985043880e102420288c096cf0abc5b35041880e102420188caa07f05040cc503d8c922af21a8c35104ad3e0e7c1836c96ab0abc0e4815b16a940ee23e82f4a0730b142d48fc2a06f107c7fb81329e7717541218f3aa06b12042c9425d855e010c023825ca06721244808eb3121140c62c68ef0a05f3a0c5aacb5505412e86225843f0b25116609f814508b2111c5d0502d87ce0db2329c653026940ae15b857aa0531d643a686c30ed1409e1e28942a04b090c80f50238a5a10ac0318b63003d408621583729aab0adc7ff4ce199c204546aa501f84b215fc5ca501d8d520f6a5cacedf1729166622b84450b31070e04b84e30385405615b86c68e071c0c4c54fd982fa14f41034703a02a167411b8a8b1252288c44d82b70e0629925e1c2a70c92399c3188bc3011a3f62381cd951dba2a0c15682ab0d8e2a344ee87030ca9405653282371dba0af414382ad05562a2c547889b12522a3480a89dc86d305cc1b44e859d0a178a80acbeb20293a362398e8ca037120c2ca4fd39fa62a3280cc3d31bcd405e08f812110ad4056382869081c301b4070427d858609f26d3c1e91b4d404e15d8ab6a02310fc23f8ec69d7b0aec75e4ad593f62b5c50984e315f927ee56a84df13f52b5656a8a1089930acc264500f85660a8263dc4b718f5403623f850aa0170b142158fd10a66181a7ecc4d703ad3f4e2c68a7a9fa310ac22e85af0a72181a0f9c21b057e0aac0f94fc3849609ba74bc38d0b052f96732871317c9) (ReplayFast.packedGroup 6 0x19b435185d50ffa01542d28303062a30ea12fc04917f62cac0c98b1f0ad62e7412f8b1a8ad72c4c24c8061162e0a7c14a85d50536127424d826f167208145998f6903c619b474b86a31d490d7e1d585b48163126403085d70baa02c42da425f963e2c4c6c48b1f06122c8a024c05117f612a40d0804904be2c4c58d8bfb163e12345fd830d0b862ce41af85cb1cc2171c5938bc5166e2cf41d58f2916650d7e18680610ad50bee241846284bf012402885d70ba6172c2e185c71daa175c5a18c93196e32e460383ab0dea014c6598c6b165a321a024c4850bae174c02485c70b26301a024c25f0e122e7424285d70ba60bec2508593090a012417e835f0c73171c643435f86363cbc37185c71966152c244863916d60d7c65542fb8e12097c17d87f11e0f1214231c5d70ba6164a17dc31b05f5097e384848517f6175c2e98b130b262e745fd8b3708c6170c5918b3904be1284599470997f61c2458f4ed38b862ce2384cbfb09520684384856d98c62ec42b68c7480b7170c02d4c1582362fe2384cbfb095206847698b9d090e2fc40298c150e121b8a62dc11b18b5305660a86389da72e742a18bb118c6151463384a11793170c63741598bb217542a081df02b1017e1ad8eee80a3017c0c98051179205bc2e18050976317642e98bb09793064c5fd85c316552f162ec85d30a8615145978bb1839a3cca3f8c5c7196d05be0888bbc80a30a6c14a826d17f601440b745b786360c9c61b416f8bae17540b785b7167105be08885d70baa16dc5e4405197f601445898111176101465fd805109422ce40888bc880a32fec028805f03260a6c14a826d094e121c0c98bfb02de19b435187f1073a2f145dd8111163d2f165fd8303060e2f1418d8ecf9f9a2d525e2c30717f62cac5dac30d1f9a2c6a3f8c5d50b71017e14d829504da2fec1f883f7034231643f884870962126c1da805f1cda32ea02fc051052a0a6c136805f053e0a5410285d518262fc463381e31d2d017e14f8295040a175402f8bb1180a0e9474b8ab10a322ab202fc5d51ed219b4351805f178a3a5c0f18bb49d2f28c42d28a389c53314c1878b3c8fe304fc14d829504da2fec0d0847918b217642eb8b9d08ba06841f883f7076a0a6c14a826d1d2e38a43f88b3918de0c3c62747f18baa1fc274bc29b052a09b425d8e6d07e20fdc1da85d519761fc63fe85a50fe139b62e985d50c2138a614d829504da1fb261fce29164e316c1878c3e9c5338a458d8319186d38a61858325163d31662eb85d518b135f62e18cba9aab355461f831f18f1355619183291875336666c8313063e30da66ccc57061a30ea60ac3071f992fee1fd83f1011d2fce2e18c2e973b17642eb813f05be121422e4b8186ea171c6554b7f891612345f84b778b8630225aec5c3196d2d5662f8c43061e2caa5a1c46508c63132012c499160a1b6c0124b0b83763ba2050c37d09be0282182c49b0946067202fc05f074a0c12180c30906aa11a418080011ddd271614b8fae900314640b8477585561bda237c0ed1b0e3a6c3ba4031806211bc774466b80ca3e3231ec54f042910e601681b90f3a19ac31e84390cc63cda335cb050f3a3a8c33547538ea627120b6c1e5092605b47ae8f4a8ea71d4c1888800938b37fc714831d100126660e589f891d7014c03946ef89323c3a333c35b005e1bbc33348e9863a0c446ff48019c1a0c2c71247538ea638523bac3b90dad1d4e1848e3c8e97107c2198ecf12e91c8e154907d05a51b1606683648cdf10743374695855635f232fc2ad0bcd18d61e783da8acf1b443248e670c6218640468f8e8a4b091c788865e89f3189436a44ef855a183c5fd44c3896215ca1a4c4f30691125e3058d9488b3106c1df8430871b01ac72c43778572414a176c05505d90d462038b80849b093474b429d853a008426b828b03b10bc615d86c483bb109c1b74157884a0dda08bc2af1cd9038e03084968143101c40040438c1e010c11a80e30ac62cec157855f20e6149429485310a2e183408b80a3013e410c0ab80b9059607741e79095014242442188ec30d9e1b442cf871320de17c44e241dd8022158c59d85290a620abc5cc8f3503ba3094077908483bb090c157835082af0f3c28b8b3b0306425405190430136027c04682af059610c436886490e463e745f480a11d86320c0ee80ff0b69045e59d82af20e6145c06a81d703b2029c05c86a50596056c0ae9045079e0a5c15782f71ffe11740ee8f1481c7183c021837102ae15a407180c31829038e1b880c3008608d40ab856920ce410c15781d9052e0b2c0eb8371017202ec72c80a70c1a045c07182df05c2007419e8c69076e04146418ed30ea5038e0ab84af2086010c0ad8235055e15a4839808906e202d405c80bb014e183400f8c9f03ba038c1db82fd067907767618c830afe3c1a071c38d055e038c12c883501ca167c34a9057109e25a462a895681c70e3412980e301ee3fdc42781dd12d208067598956822f410c72c808909861274137811683bb107421886d120de24ea0abc371008608d47bd90430186010c11a857309ae008427d8b3b016a02e405d80a7055e183483b82cb02ae077484a82010eea1d2c1e78d548403010c11a82cb0ae6135c0108b3b0c1a007c157907916aa307484c41dd855e060c0ee8fdd20f211345aa8c1c82af))) (q (q (ReplayFast.packedGroup 6 0x2ff20e5c18700a20c0c00081cb06aa15444d441cb89160144234804500660c0c16c8253000217642eb85d30baa04fc0e58b4d071e2d6c2a2835b00be32144d587830efe26b434984d908ba185425085a11911072e2458051008a094c2eb85d3182e154c0e5418780a211a4022803304a6175c2e985430a42122c2568ed10dca0e5474e8f3f030d14862a1805108d20114019830304a600042eb813f18fa0d544cd87831dde0cfc34b803b0dda05840db8f7f167e32821c7c469091612b43728e9d1e7e017c5ad4051808a0c0c12985d90bae174c0288c8108fe142c2a1856118fa122c0e5ced1072a061e2c98c8680a30114181825300020bec0288521039611b41ca899d0f0e15ac64e838f030d15ae00085d90bae174c09f87a308fe2d8422e84af0a1514860008357134a03b4430405186060bec0228001091614841ab8771134a155c2a58395185632cc0288caa8a43011417d80e500020a3414d81cb072a09644c443939e1241e2180c48b0aa239820e5c00119561e8c5b5418784a600042b587a3165e01540148683030d033e2578610808b00042908f970606094c2e98301190e01140678b5b03960cfc1c941cb80023e5c64385d3039616dc64041cb88f217642e985610a15033e0008f97190e11b418182530bb20a7c2eb82950ba604fc3d18c81019e305c0e58479086e16243ca845d093e126c5fa8205190a078c4bf45898bb2175c6468e6d095e11742c68786886f174c1c9c99d0b1a26820e5c2d90ba631f419f848b0aa626743bc89a1133612b42c484db086d033e18182530002174c5a681cb08f20cfc4d0899b09d225ba022c3010a42011460b8393019e2d6a1c9c301060614841c98c8100023e5c64385d30b6f0d6c28fc9ab0b1a2692022c303041e0e4c0008f97008a094c14f828d0a3e31f476480cd03b1147e6408c8708da122c5c086e51d3a017c0668b5a80bf00bc02f4393800201142ec85d30f4611fc1c9850b16b6305c28f8c850abe323228fc2530a3e031c5bd45618ad23232180c0010a423e5c18185d90ba60c041aa83570ac211e42db838f0a16157483c438f88f2094c00085d90bae04fc6558b65169a308c1c7845d093e126c60085bf9f0e32a21c7c77d0f0e0ce41c78c908b6f0114000847904a617642eb813f0ad61e8c59780291de632a424d8def08b915ae23c82530bb2174c5838b650052142c2ae8ef316d115861ab835500023e5c2b5856100021e8c59781111ea22f022b5c0011f2e03342b0cb6b0b8e2d82180c3030002269418180010ba626ac2c6852100020c0c2e982531f2e17642b08ca309160c0465587a308fe142c5b585430ee10c06232848b0aa212b437286e31d3a3bb4180456180021e0c2ec85d7052a0a6c09f847908ba127c24e826f132514861818b970a42175c2e98593172e094c00085d90bae0a3414d813f04b226140b1800d0076010422e8b0d067e2d04244849b174d1486000828d053611fc76f8ba306aa261a24ac6f10a4110ee2cf83f1052a0a6c1fb8bbd076a09c41d289948707078c4bd4253860e094c1c18d8d0876125418a830f187512565918309163510ee12983070706363458f856b186d0e0e1838fcd060700041fd83e906c61e8c1b042ff8b6e2c7c1868b1a85db3be4591831b18ad094e129806307e20fec1b7426998be310c1848c7c84a70c1c0008382831300041fd83e90f4e26641b34049864231f2000c189000201240888bbb022a19945c94049809200042e38c6a80930004024818d18bd06260008bfb163d00065fd825305fe2c6c5918049031a2fec1298b2b08ca09a42458189162e155c59487710dca1b8c5838e9d1dda0c04000847f165d000624585d90ba61ba41808001165e27cc0e882ec85ff01242ec83fb0bae0fc416f84851e120db2134c049031a2fec1298b2b060e2ed2129c049031a2fec1298303009206240c68253183e17642eb82ff05be12147848ca104d21a843578c7d0d9a0d3c21d426985fe2e74243826885ff01240c6825300aa310c01482ff0092063437742ff80aa18b477682ff092a329217fc05504be0e7417f42ed869e144a129c04904a62e7425285c70b863c1c65b42538b8e01242b082ed04a6324c0888bc70b8632dc2cdc3ab04bd094e024859b04a60bb408a811117362e1c4fe85c31751166e24185d70ba6166a2b0c5c7189a04540888b8f0cca2eda1eac5d70baa129413585be84bf175c2ea84a50b6908565918329164d064e25683d511d502fe2a4821480a315845d8404980a2012405f8b9d17fa2fec62f8b550162064a05fc25f009201445fe8bfb0342064c2508c5f194202fc5b0848918f91bbe5fd807306070c1c76740bf9942317c0628b7d017e0c5463e41938092014412f8ca50bae174c2e08ca32036094c0acc115173d01461468295032601442588e6d05a5014609f84790326097c0288bfb0bb2175c5ce845d02b230dc01483030ad70c8462b43038bae175418185b50756316a181cbf100a631bc7d18f5e82b30a5414d8303061e15ac137815905360a5413785d50dde1c2425d87ec8e1339b460546ef8ffa16941a24159985e30243f684bb02b23e1c65a456b86060c3c2eb85d50b6a0e741d58c15068b361437743038bae17545f684990606313c2da839d075630fc73f8f4706890c0e5f68499052a0a6c2cf8f5f04de) (ReplayFast.packedGroup 6 0xf841c7c33d071e0cea1f0c2e104a50ebe1b58635011e1b440fb880a874b029c58a408f86d60a9c20983a5011e18c432486510da21c44219841f1ad61d72047c08d06d60b7c1d281cb08260b841f083af1b321c3c35483db08660edc20c808f06790ebe1b583a5075e0d7416f8c39187638342ed844d08ae163420b881f1cf6183421385b5104a20642d28e0a875f0dac1d783a487c30b7c70685db088a115c1b28f6f0b26135c28b855f1c1218642c6870d103e18942e3855886bb0a9c20980a11692137c1f0835c875f0ebc38786a907b60f1440543af854e35ac40543a586d6176c222845705be20742c9858d1c110dae0e5836b1d6620721b5c36b076e104c1d283190da210c420f8eb30eb90e961b58413074a1b4475983ae874b0b7c3248e6707490ebe1db8431083e1d721b5c2df06760dac25d83939d661e1a1b5c36b054e176c229844d088a007400a800d08ae0b7c00c88330726142c40783011692137c3878e11086a04646c3439388a61134222845705be207443986510e22186434884d700ee1eba1b5c2df07260dac36886491cce0c641d2c6310c32023426b836510e6202a1c9c2df067a106420f841d07261db422d801d001a0b8400c902306dd0e4e16f833b067a1134222838f80fa12fa1b5c41306cf0f3c2184319854e0c0e3248e67081e18c2180c35706aa147217dce870c31094e296836c83ef19247338d87072a36620e6c58501ca2eca0e5ceb310050626046851c830f0b7c19583191be905a61ca816881c737941d28d6e80e70c1c2398e8880bf2624076885e80b70a9427084070bc501160dc802d06b2052c772879c805306f405f4001808a000463c8029173a17142e58c89093a31f2022c05b0002011463e405b80520ccc7e6404580020bec31c40238b86172c64a400197f6016c58f805b00522e74000849f094a2f2462f400180be016c000802913f206dc5ce802318be304c5f8849b00a618f4633402380be016c0228029173a121c129800118c61e8c5ab8c1317e2008c21b85c303c631bc2508c6680bf016c022856c80b700a402f85d900520b7c2eb8485072601140148b9d0002016c03980e31846307c3d1849b169e122461340e384a600a45ce805b00e60114243800101c6126c2508c9d0f46062477f40e3839601140148b9d0002094c7c38ca919421e8c24e81cd196a008c0714073830e2caa02dc25300b601cc58b8b131f0e2cca039c0450002094c02a81cb03ee01cc01181cd0f4616fc61141f789d618b20e6cb4f1f0e2da20e5c0450002300460287a309122d2a02dc029173a12840e58b7700522e74250804500b6015412981cd11d5016e254800103121e8c02d41cd84a634a20c4c0230311072e0148b9d09423b4a0c9c3af0b7106265b085c316dd030602980be80bf06243664045800200a44fc86cd07f60fa426b80a306cd00ce2468557032500a60228071071e0c0c0198253000230dc014833f00be318c3d18ed916ad017e0198c3700520e3c0228071067e0c0c129800106aa266a014c045006630dc014838f0606094c000813f08f2017c631846906aa3bbc34b86ed018206dc0e68c670396150c38341cd8a8e3dfa060c033186e0e3c02f8c6306aa0114014825308d23bbc349867d08f200042ec85d7027e3b24006845d093a127c6378f5f17e101161c78303006604fc0608479186e011402f8c6306aa41e40e5c5d90bae126c22e88130ac631d202fc033060607342b48c74808b00cc0228c13071e0c0c2a18555039a318a022c0c100662c7c0fb81b7186e11e41c7830304a600042ec83fb07e2175409f8045169a318c5ab846906aa017c34b86ed0602150c2a381cb18cd0c062ec85d71efe319c24d856510261172060c033163e034c1c78033186e317c1808c6304a60004609846316ae11945f8836b01822de2232d0790002033a231c55108ca199c4b5846318ce1a945bc4301806630dc1c7830304a600043d18045039a0c045ab8c130a8606dc01783571ad21a5c74e8ea30dca1e745bc84630d4a185c633446396fe1dc2230c54706b206f47bf443780a63ea21c7c03318ad0c062ec85d320d507e605d836e819f0fec1f880ce839b17642e9900c8397126c2a081f906dd01162ec85d308fe0734289403380660c0c2ec85d3008a311c23f850b20f2157c62940458066011462184610916094c61d8551095a1b8c00083fb07e213ac83c8bed019f1a941b7404580660c0c12980010bb2175c2e9813f08f2072c0678045189e127422e87950f06137c3c841cb8bb2175c3be845d030f126c83c4045827e0004129803308f2033c61d83030baa01141ac8b53169a303c2aa89c30f6a16941a28bec819f314c028c56320f101162ec85d70ba617543c1845d019e314a019c30305b2094c00085d90bae174c2ea813f008a00cc0288469030e11e40e58355133626ac3c1877f135a3bbc22e8693090e126c24e84af1352151c26c8cb50b4218520e5c18708f20144022830304a6000409f84630bb2175c2e98c87086e0e5428f89b30f0e137c22e84af1361061e028804500660c0c12980010ba6061c24181cb09160c0464383951366269426f8ed086033cfc7478300839731f46518355072a26920c3c05108d20114019830304a600042ec85d7030e072c63e83550f063bbc4d486930a8e19f46508f091cfe)) (q (ReplayFast.packedGroup 6 0x314c000828d053600740068169072a2eb412b80f282d30004146829b04ae1f6a0b1c2e105be3fc209cc19502c5038e01487468183086c7484099800639ea039c073102613a43db407389be13843d2406181c6373a017c1b90426341a012c099004a0c1c226844500c212f404c802f00e600942758060813300940178307002a0034185831d018201fa047c029107101ce16f875280c30b7c0308df9065237d2030c3170622380a012c02f05be0d740b481f7032e064419880251b5a01843a9854303ee158c2b48187011e3842030c16905be04e40fb402585be05a41ae802f03ee065416a8191060e113418480351b7201840128e35060201cc7e08e3b013238e2180c1690612009471a82df060207da012c169005e0d7416f81f703220c246dc819505aa065c1988025018e34f2047c4cb011d026604c8f68804b06ec012408f8922023a0b4c02f05be37dc1ae81691b6606441c9416985be37dc1ff8d8f06ba00bc70e831f1c4e065c6e780cd02d20d5c68c42138d02084a1ffc2df1bee0d7401781950727389c18f8e1c87230b147e3435d805e0c1c00a800d00fd0cc66eb83091b910c062b4875285ab0b7c37c80ac847703340eb41f783ee38041868e3283ef0c4c1848e0e830f38dc1848e1282db4074387416b88520ffa05fc2a91d2900be01782df017e339c678830919f502fe16f80bf062a0c846fb40bf85be38041878e1c81331b6c7dd408f80c2078c7b6869c8053023c183844d088a0b7c1c98029017e030418e83291bf212f416f8393005202fc04780c1063a00bc1948df9032e37140c88da9076e1d4c2a185630ad237f46fd84cb0132031c69940c1805e0b7c1db87531bea0c8c70f81950322065c0568db11b9a00d423880c11c46078c249816b0a8615a471084cb1616125432e416b85be37d41918e1f02730c1c22684450979030616f8df50646387c1db8753060e111478140bf811e00bc16f83b70ea60c1c222831106160c5c70181950322065c0568dab1b8e018405f8f031c0d02fe2ed8453088a0b7c34e86691d7202fc30c8e050e1e15a421a850d1b0e06dc58740bf837602fa017c18705be1232014c393011e0c1c2ed844d088a00a4060832106020c2418f802f19f233cc25e8f030a8615bc2b48cf719ba33d4234813919ae00d40dd8ee916da3dfa09cc46909960c8418f830919e62c7c58e8015001a3e5466d84930132330409c86eb0cfa05aa09cc461018632fa04cc05902d900be18f830908a6111406680c7066202640ca818b1a72346c7178db501021c040178e2d027206dc0de83911c5504e60f080590f3a04e431b409986120c7c19880c7019a08ec01a847103ee064404c41f786120c7c11d833103ee0b52198c0d31baa147c6e842d59b6e147c6da423b9b22147c6c941f7861207da04ccd391a3602040dc80991e6d07de06980c7019a066c28f8d3b087234720b4c0cd018e346421c8d36818300a41c980c102d2023431886510e220a9c6b5881c83bb0c9c6454169811e007400a800d05be006440e82e7101e0d9426b8c490c31030604782df07b61b443248e6703ee103c6c386311b321864015808d08da135c1b281690d36187c0a580ad0fae053c3d28465037a08ec6e68cdf061a06546ec402985be03047068df5011e0c1c2268445005203340618ce5063614b4701402985be030461c8c3b1c1a37d4047830708a6113422282d5002a003422b8d1303ba339402a831b1c0612f4781856f0ad2381c6e38e050922132c01481bd1b563e5405681d7026e11ac0a587af0cba0f6c30a86d10b0e31b20eec2df0182383406381dd0662157c1b8433185be03040698dc71a260e4c70281bd09b20f6c36886491cce36642c282df1a26371c70281bd07260a9c72b87a90c661f6a0eec2df0182034c6e38071011e114c226844508ae0774702835d0c9a192435386d106610d7616f80c103ba38140698dc71a2606f41b28393054e395c1ae84d988a6113422284570f5e0cf43f1433186620f6c2a9883283bb0a9c26b86190e1e10d435483db1cae2072060c08f05be13646fb80c11bf20cb40ee8ce28183136416f808f1bfe147c6718445060e113425e856f0ad23c0c6fe80c101861512060c2df1bf6371461a8c37002a0034688836506b206f406087a516a236a22a2c4d905be37fc222808f060e1134296cc7f097913661c9808f05be0c5418984d919da385c0668191032e031c68b8daf1b9634d424c8f1689b3023c1c984d906260c5416f852d19d20776063808f060e0b840ee83d68a5b023c18a83070826113422284bd1e0615bc2b4851f211a0b7c675801d002a003400c8365197a0d6440780d50a4302ec053875920561f0a28fc445060e113425e84eb818e31fa26cc313062a0c1c226844505be1d4c6738e0f0322065c6d68dc900c2126425e8f030a8615a47098e1103c61bcc34e448d891a338c1888ce4891b0c741858cee830f0c940c342fb85f6361a244c243055e3e82243d08315790d76405835d103d119602d881e88c71b441ed445b827604f433844378da21924439408f811e2074076808f18aa20721d7c2a906d7090c458433d845a053c0eb41cb818e0cf2047c36b0c6a023c1d782df0acd023e04781cb0da2103e3248e670c620d6c30c41cb86d6072c209844d088a0b7c1ed8433076e106420f841d0eda) (ReplayFast.packedGroup 6 0x10646348197076e023c21c84310d9e1b447328649002a1bec3ac871f157a1d320cbc00d06e20b7c0e541858c42178a0b1c29f0ac90316189832d19c500563b68b151061003604780c5002a003428b853102c61d643a78405057205a61e7806e82c7031420e80150a2e0b847ea82bb0e36196409a80a706de109c1e7806f080a144a062c00d018a094c0b140c5818a00341298015102e101429887cf0eda0adc0b4855d079e1db40c280a70af506163708fdf01c505a63b682e105be0cec1db857b206e029c07e836f084e20c2062c00d04a6202400a881706f203140b1c60f01c50316062800d05be1584066855d071d031600682df08da158c7068e25061e33fa04cc2a91db901de0dd8d0c803b10742f84015801a058c00a800d04a6145c071841d003a10240b8843304ee1b44324821302510076006825301c6107400a85170e86101c0b8843304ee1b4473390890bc1005600682e105be058c00e836106ca01dc00a800d04a61d1c28b86e10e3e029c6e04015811a100400682530a2e005200ec01d001a140426b816304a6145c3a387430e4a1c7c20382a500e73a147ea401d881200342ae855f02c6094c28b82df005221143b482bb00de0edc4748b71100d005623080e31faa00a438b87b90c92425a006c2e105be07e42ea800d002a1054828836309ae03442344015801a07e40478185076e00542048029085614fc0cb8596802b00340398460801b07e4047800d030a0edc170842b0a7e0dbc21c80a7002a0264014801c802b023c21582e106de029c21c83b7002a0076397837d00390056047842b0baa0054170836f0196030c0258e7b076e182c718821705aa0bda04cc81506fa20fa039c1f9011e17540c283b705c20b7c215853f0b2e029c39382b70af6100473d9005018a0d8a00ec76520561f2200cc0cb07f1003621781f90baa0614229844505c20b7c00c800d09ae143c1e984291cf60d8c0688020801b0064039842f030a023c1db9005001900660398185088a115c1f280190b26007200cc1f9085e0264718807307ca0fac156865f0b3214fc0fc82c10baa114c1708019036a0a841b782510196103a04cc453088a13ac287407383f2175421785ff0c1605a422984450a1a105c039809882d307e4047860b208210bc22984450a1a17fc2fd8185076e0b7c17183d302d20f6c23083b50da203dc1b286491cce40dc0468277025635ac3a1444d8e7e00a441f407380e620fc3dc84e31029003622984450a1e3f7c006442f83f214fc11881f9011e10bc0c283b70a2e113422282e108560dbc0538495097a031c236872d0f821d54204902a892b023c1db83db08560b841b78495018e136224ac6d50c4a1b3c73280a705be12a42ac84d700ee12543ac84610c16030c18044958582107c09a82b70a4212522b3c22b1675007600e8e508993182c264442f811e07e40c283b7085614fc3e4873f08120b841b780a7085e1d922b2c00103a903ce15d806e801b03cc006456185be3834712830d1c8915166828ff883f307e421383d3030907e622684530a820b840fc42ff85fe2d520e1c2a3038514be0768d6481c7038c422452d883a107c3b64521855a182c169438f860239320c2c44d088a0b7c1c78517011e00943aa841f0a5a1b3c38985211faa0adc0c2452d804a023c1b38403100514863898e65011e0b84171841f026604d47ea80f7014e3ce41b7842b0d8e20c228fc2771cad144e363880c89d7105428640c589ae031401044d985be0cfa24ac7c309be1f2a249c2a905a5124639380290f9510be20f82b70ca610ba246c029105d11b616f846d1ff60c3418dc31b19c911b616f8df503ba387a235c3c101fa40da198c2c7066111a60108d5088cb40f4368446188c21c7a231c2891d291186014876884a70b84215825288731024202872e881f2f7c16943ff80023e4a1f0c2b309fe179a0b1c41502c5023e047873c872b182c38143938c1e13fc7ef43318a5e0822047c7e30f1a023c41e83310ec2088c3fb43318f1a08dc15483311dba1fda1aec1a704222cd2198c7c7011e20f4229844d088a0b8422b80290ec220e42128ebd0c1e20a4419854116321c6c32c86fb014e14aa047c78d046e0aa416082d30c16023a18bc2a91ee50c2e17082df0a12028c74943019c1a0d6c690400d8e5e1d0c2298445001a0b7c00c80a50a261c9436184e90e1e386c69386a906ae0f6a145c24303ef0af413640f3805220542298445001a0b7c00c80a50a261ee404b8abd1a2e349c324835508c5007600e83d880633a6c1ed401d81e607dc00e800d01de0edc145803105ef358416f8d59082a0b8410b83570d56342210bc401102214843704031876e03cc180841505ee0c1c16f82d507b638343688395042e192434d8abd0c3e1f6c3d48031015a053c3c3430181da207217bc0ed10150b5620082e106fa03b416a881e851703cc0fb8415003a003407783b708020b8416f87330e7a1cbc14583951c1a0df439f82d58dc240b41dd83e1014e145c17b428b8e5e0b7c6ac828b1a120d5c6b0428b85c21aaa0fbc1f701e5084e01480ed104104c6053813083ef42241db840105c200a441c836f0176065e3b480a720561f2a0c3c2b900dd03ce00e800d05be03cc73d828b18a217a407781871755065639c80fd0e3d061e1ca8169904200a439940f385be))))) (q (q (q (ReplayFast.packedGroup 6 0xa3414d80630192066c7c6807e8067012401684a900022fec0d18032807b171c5ae4033819e41e2013cf5504e205fa011c027005a175c1f885d507ee1b640114027805a00f410a8049005a00f400085cb164e306c5ec8bf908ce009c0198c7880ff09544c2403d81a6000401684a903360a3414d80b100ca19ac03f8255007a35544c240b1852a0a6c136802307e217541fb81928117022c05889d709be277a058c4e909c229ca045ca7513c2138c548402d805a01261688034805b00b45fd804880a3003481f8c7a8093174c01a85d50092014425b86108093003400085d90bae012422e849f01160664262408b89620142024c44f20c10116000814d17a22d3c0df8c22805b0004146829b02b20124058819b005a09540668b9f00022f7460f829f051a174c2ea8b6103a606e44f089e310de04640878413191e2ef42cd89dd194a107421886d11cce17046cc402d80920004058819b00ce306460f800d007200045ee8137053e0fec06380cd16fa022c5b08c7d008a020400f802d0372327406b80dd02922ef432e866100ae3a8c309879d05ae0d3c38a8c428163058c6218113130a058c621811300920004146829b04aa00e403f80670162317a0b1c001051a0a6c23e816282270b94134404980020a3414d8b2b0346044c12b89850092058e60f800117ba058c4b681bb03720c2a089c00117ba2cac01381a3183e317c17f805501620c446218471022a359c5cf8b61022632947a8843a8227365c0b740b1983e0a7c14a8bfd04a2329405884a10226328217fc2f105fd01260248c4282b3034c595815902dd0c4600085d7051a174c14d8fc5090209542ca415996560c44000828d05360c4c0ac8fc504ae3b02189c0dd02b10c465958c5f00aa310c17f8115173e0c447a88b60862300045ee8c7d061b2c247828fca86172d8477d8c9c80a7014c7ed42f18bae174c81a4215842a0cb41978c7884d3336413442e1983e305c1898c12840b2dec1898b78831f2ff45f8831317e90536000818f029a2f820c7c1bb03722d920b1c001053e0a340e98efb02c505360de8b4680a301442624113840a0e0a01ac035029a174c2ea8ca70b8e35f42638cb8806b31d400682f1028200d40008be70bb20a7c2eb828d0536044c653849f08ba0b8423b847320c6063c7148cb1186607540dd89d4822700d459e811305e209ac6be42f180022f9c01a8b3d004e0a542ea829b181609bc1368c751cfe19a475c8fbb023632e464c83ab1dee1b9c65342e1806a0a3414d847720c638a44c2411382222f2a01ac113006a0bc4000828d0ba60a6c1708cb904ae0c2c0c886ff13190c2e2eb82950baa0a6c137826d093a0d7a170c5d70ba60b82178c035029b175c2e9814d05c311d42c9414d98b232ec2e08cb8806b329c0898c75091600045f3846701a630cc2e982e11e62314c01a830d029a198c75c86990dca3bbc2568375069e150c1498cb085c3329c2e38cb882270b8460585d707e217541fb83ad1932044c1ea82f0822732640898bca85e3171465d42e181a630cc64c82e10cda1a8c63a8e6f06223232170cc7509322c140638b8484a30a5414d82338b3e09bc4c8419781da049a041c00d03b207540418eaa832b0b047a14165852e0a2412a409d801a0274824412d801a11fc19a410d801a0594025400980123a9a071c57f1f85023e04780e31a3e0d5468a40e386b20d6c700408f9c6a348c1ab8e108053090c5f54015854e04b2006c19704a2023c0ca852d08661b3c3898233002a0c2c006802901c61da458c82f1092100360cb8251011e065429684330d9e1c4c1198015001a174c086876d1632392c3a7410d832e094404781950a5a10cc36787131cca08cc00682e1021a0d8415b8b19026604d407e80a70a5620c2086c19704a2023c0ca852d08661b4432486cf1cca0054155800d057e3c740d582d505e2029c315813501ee09dc3fe87eb02523ed4131810d018e2c821b0ce6505c21f3c15d81570d8e109c3e2430b832e094404781950a5a10cc3678713046600543a3871f16320bc43934195832a094600a808f080e1024202872f06161d0a0cac08f001a065420c841f042e11820cac3610c1611841b0860b032e023c21986cf1cca0b04006836d014e065421486070b6209421b6c00d05c240820cac62b162a12340ca4361801a3f3a119c36d04660054118836110820b04290844c86db08cc04784090e7d0d8611987650576023c20f8197001a10cc3678e650e2604d40998975014e03dc2cf8ffd0d8e20aa0cbc233011e0034170836d06e210ac21380a7032e1d94420873f10561bec2048e650d9e11620cbc08f06fa00341b880bb014e0b841b6842b083208cc00a838f0616065c40b83610f850e3e23080e309220d8661e86fa86770af47da430f883a2c6217bc2b910010b8e160852085bf34c46d38df285ab0afc129c21b1d15094639580290ff508ce047823304a60034071841d079e2d8c21886cf1cca0dc405386fb08c108ce00a8233001a13fc3078574847308e476e42178c16367a109c2a31cad07e615d86c683970b440d140258176081a00ac015001a0b7c7b7800d21190056047801508720b840068371014e0db4213842b0176072c1eb80248397202470c8755100a0efc2bd41b581760dc20cbc75906fa1d9200ac00d06e2029c170836d0856) (q (ReplayFast.packedGroup 6 0x255a102c3db0866107420f81cf878a255a018c873078e00c20acc2c1055a10540ac41198232330a0dcc2c704a5064e0c5835e8017002c102416380160d3a0acc00b042d052e00583108293002c189414380160cb20a0c00b039d04fe0058232806b002c01a40838016020a04ec00b013904e60058162826f002c0ac411380160522084c00b027103d6005813681af002c08940d1801603d2067c00b01ad02c600580ce815f002c058407f801601fa024c00b0091011600580448067002c019401f8016007a029c19f02c1013668381b90431004e26b8bd48017004c0058141027e01340294059857239a2009c00b00b2174c00982090512064c14682b505821dcc3c0878f0f2e1e2c202837d100101663c9800b028604fc0098053055602340ea84d70a3a1c82029c00b028604fc0848012801708dc06982d1047a113c223800b0592014c17c84c10ef63fe42a28e45064e33fa029c2d101a208f43c782c9059a1e0406580d3041e0504183878b06fa36f46908d4119fe014c02c8081164a18bc3168eb90c7e052c057855b083e0bc2166c781088e002c09f80ad1a1a0d5c17e8d8a8593034411e8455088e0e3c16482cd04620e0c2868ecc871f032c2e982c9059a3d4c74141938146064a1c1c3e907d63a0a1b6c7131cca10941b6813286eb03dc76b436d8d1e25d2150cf351fc6180201dc0670076120c1ff426784ce0984150400580ae0204002436984923f821b0c585175d0d7e01d8fa4869f048c022829c840b0b0c0d5820302f6174c1598205008a048c7d642058566174c16181ab053a3b14102431f858a3c4a0cfc001033d065e206819683bb0c7c0ee428f851e271219ac2c3069d0c2e108833483b708d418541938566076a05ec609017905160a2819286b315747464281857a3b0a016c479005909ee13d828084bb40ec12e416381ea058a1a7c22106d105261628148869711cc808434980163dd219ac2a517a502262398088865b10a41198602862710a4188c2ad0582085a134c24b0b05085e3058269042d0c362138f5a851b0acc146430b8146304203bc20f00ee351c0f08dc285ff174c80742f189f227da16ac6fb03ca3f52104c20900250a3627f907283b7050c09f81da85130afc10d820883b714240ed424f8a322fba0f4c257039a09520e8c0e51f7d06fe37d8f4f1fa906f620f83cf080e10c2052c1e903ca369200bc3c7031d004e0528013050a005a052c013057a1f4203bc51705be07940f18d2c8037069c37e40138036004c2e987e50026006c2ea87df0fd21d4420383cf057640dc3e880f703a1006e009828d002f002c00d8145027e03bc12a40138016050c0098145002e01dc15682a107d6008402584d7014a17b427781bf037a004c025808d028204fc0ce87210e921e143c5876f083e0f1420684311d36425a0dfc44f088e12fc7e0807d207d01de14481bd00ee0aa43cd4077851201dc0dec1430026051432082a080ef0b3c144824f019a04fc0de80771a1e06f609f81bf037a360a144c28905a6050c0a282cf0542004c025808d207e1d2439087930c621e2c20f84130c921b441b3424f80423a0c144824f05521ca43f2807d08261f4c3a887df079a107c31086188513050409f8199049f0aa43bb420982860514155907320d20a820fbc11b1ac507460a0814503ed05362d883b281930a1413640bd89da02f430283e507de3a7c14484d4817b0a141488e9f07ce1352035c3cf07a100fe0b98ec2801b00341f983fd0d560a72006c2f1057e06ac1548e831ce601ac01f800c8083010466881151a9501060878111198900fe15f82a9007e01ac0e8825b03562dcc23d80c304120324101400d8c4e0574020800c80d70bc473a82bf1ce606ac1548e7d03a6056c035814d017a134a035c2a90356074c15f82f104ea11fc5b98e83026e3c7403582d4807f06ac17882a9057e00fc127829d054100fe15f82f1007e2ee407742f1857e0aa416983fb07e2174c2ea83bb0c210bb60d9834885c3145c0b8429f88ea3a8214ac53f1e3909a601a860284a3106c0c742338b5a169c019421587821b5a106c53f06e108160d58edb043a080c740812d03a5073e29c8533006506ee190830c833f07240e782a0832712742c08032806b128474f84cd0069063e2018430830b10ac1a5853306e505fe2dd8f3b0b690036006852482df00345b34163801a327a0acc00d20a905360068be8829300347e84139801a402a09bc00d1e21044e006853481eb003459f40d7801a368a067c00d0b5d0326006833481630034278407f801a149a024c00d200501160068f9c807b003478a4035801a03d2019c00d08b9007e006801e805b00ec09c40238046011401680c705d9008e01a82d1008a00cc01684a900020a7c14a819b040600f4011818f09520b840f08204804700b42e9897f0baa26042cf8023076e171c4be8407083a414c218827720b900f614f829504060004254819b053609bc01e82f116ee25e45f981e116ea0c7c5bd4045806600b42548001008a117c0cf4045933e00cc14a829b0466175401989a3083a008c1db85d31342101c21886cf0e26011414f829506ee17c4106897a808b00d416885d5005a00cc25480010092067c4d185d31342008c1db829f051a030c0e9896f008a0a9426b899f00c7101c20e8184809300b401984a90002) (ReplayFast.packedGroup 6 0x26451444699c6e375c0f28d3c83c337746dd81e11a7d032e0a486e101960b8a22ac23105c5014e23f80528773183424c42618aaa11a2128c4fb08a908ce1dc825083170af4119403b831600ea070c26101c100fe161803e810f14641e380868abf01f40214535857614d2181c1bd054e0c0c368455b857214b22a2c2bb0a830f3c29640358af640dc05380f7006914d62138e650e2604d409980a701ee0dc41f685170bf20ed2296c57b0a5701bc0538c608a4f0ac402485e88a4b03dc2904481a06e12042bd4035884e0dc41f68035076913966cc857d012b18c430c80950122136c27283e88a470adc09980f70702148605383139ea60c4a289c3c71229143620f840508661b4432486cf1cca065c72b809504ee0e0409980f90009120605380f709011416053837089f335046de81e11bbd13de15783f689e301140ec44ed9d5a14a41b843f79cce0fda174c2ab048608cc5ed803d02020ba47da44eb854e0282274cc4107690fde78083f689b303dc1d344d58a32061a269c3d91c790c1621483050341134621389f52072050224cc52302850b7e4e0849910cd01de03b82de899b044467f41438582050a263c5b1050105ae2ea816a803b167c28b801c898311cc7cf44ad885227d224cceb3136112067a98313090112566bf8c68892340242d585b30271122e2b484b109160762182cc710609123642686311259122e14b81af04e216ac0194269871209a2241c14f0879118683d81ca8627109c370837107da0ed418985b308c11206213837107da3c6c1da436981fe0da222bcead060909a62d58268860b068422b8198833b06741828eac88e33eac0ec411b88f6119a08ccce102360462236cddb08d238fc2a68e4688d315242a98e4088cf34940eb4465829e2e2c73e446189a2150221bc8f711ca0bdc47941d383b211fc0e9432f81fe00f41334323865e0c8c67242f5886e005a12ec2f509020972226c539028211345af445f882a04da22ec5b104e5115e23c84bc88ab08bc25b85728717399438986fb17ee3f52091c1230715020e14b80828703107c1c044538b823822189c4290625113e08080ff003d113628384f700650ba62d985ab05d10c6e7fd81dd063637d2223c3890b050bfe12482fe888b056c7d98f70887b059472e825a8877053c73e81d70bca2e2a21ccbeb0d9d10be1e78eea8847102420288ba881f141427a8032881b0f3c80c426384c616047a243fd88863aea1fdc8d100b621da1f8c60d1fcd0fa61f483f087f3101c2198e990d850fde324864e87e7084c572414b8bae3b12002c14b00090fc60a5843c87df052c35943e9829618721f3c58d15cd0f960768a78843716142ee400d843600321f1c2d51b0d05fe5b9817e87ab23441d9c3d50da20eca1eac64910e62b8a1e2c01711890efe20488d2872305cc1c880a717190ef61e38ae6877703dc2cf833b14410ece00b8ae2875b0f1c571435f84fa1b3a1a7c33b20e20a02196c5091d9907a6157814f048607a2009c40700c6004c03743279ad63a6400b42f187c213fc6ce858f01a204e4257857085bb090c83a42db80ae02a416cc6491cce0b5e0a582a70826361c0958b4901b200ac6cd42c98b3e0cea13fc46513ed094e32a871712ea3d8c10bc59f01ee0cea0a5c14b04fe094c10b8eb30eb509fe13f835f05ae09fc305835f02960b24204811f05ba0b6416d834e85af085c16482f107b61b4435b875b05920b5c0a542f18832056410b82f10ead09fe10b832d0ed5094e3b3821782960b242048327042e0d7c12985cf04fe40dc07b80fd105a1f9c3fc83a78b620cea10bc3270592107c196814b0812047c16e82db1086173c15383e30d16085c328870f0da2366436f8822864f052c1648409075a0e9c13c832704a50e9e1d683a7064f182c19343a782960b24204841f08621b4432483ad065a052c30583a6875b0b240a5840905b20d7c6398252874f395c4114327865a0c9c164435f879e0b22196c2c9083a052c20482dd05b6174408f83cf0d590c9e1e2882285af03b419342cd811a13f2164c81b029603b420682d705ba0b3435a82c8859b0cb441d82cd0ebd0cb640d835f104e0ef419688370c16052c40d840d05ae0b743f080ed072e1aec32882130fea1ec4118809886bf0d7c196860b106d0e3e1c4883486bf0d7c21482c10c050d7e2d887f4817b148c05e432d9036052c15382d70b1a395c7938eb68297052c196835e87070d1c634435f8796206a166c12105ba0b6c2e882cc851b17dc2fa85170b3e0a32196c3cf02950c9e16b82dd08060e5a189c5b10769094e16e82db0242107c356414b8e760cb439d814b083a174416e82db06261c720a5c2530e6e1cec16e82d905b61d14214871d0242107c0a583270e82182c1a7cc730d590c9e3a282530e6e10a40a5873b0e3a107c193414b8e761004203814b0e810cb62018730864f173c16e82db06270484356425384a61cc2188c5851b010bf6215815885f310ac0a542f18ebe0df4731876284a71c7416e82db0242108c07e82530d821afc32d813304fe1ac4201873a85ab039418b42cd884a1a32005c21d00150b261e58396851b3de463440c189ae0302144c4df0c31094e16e82d901fa0e9a119c2a91e19087e1178153096e068a10cce650e260b5210bc2db05ba1a1a107c2c3043e3fb2104c41d083e))) (q (q (ReplayFast.packedGroup 6 0x24b4361819d0b0a23ec155892f00460ddc15c806f0b3e079c08080ff02c6011405280e1065e111c5ed807902a201440d140a585d607642b480a5018e06820f3c27104e60a5c124824b02f205dc17840ad8c92183411e82a9015a064e180885d07ee25a2056c2bd080a0ddc15c806f0b3e145c1408fb502ee03fc213804300f2031c758801e809b00d40078333080a413407b804d07b61b44306823d015a064c248821f02a613ec11d41939cce192405788e10d8621f2057cabd13c502b61678035001e0ccc202904d01ee013415b838107b61b3c09087130d521b4415e823d0ba23f545f5836d0a2e079c11f8249049605e40bb8283015a09440578045091615ca056ce670c9202b444f86c310dd02b655e82a713c1013615e823d0a860aa41218c830086064c06680ad04aa095c1ec8fc51a3e375c0268e008667003c306823d07b61b4401a835506660c121aac3db0da20b7c1548a2886670f6c3678713057a0aec4ba8beb06da167c0709008860b212c48683af12390bc605784f082e30f6c368864902e10b7e7338a6111221b0c4e983f7145100a61ed86d11cce192436782bd03c6023c014857c801f0f3c1ec800e851b0f6c3688e67080a13d412ec85d12d20a244b3400f801e38f2081c06d0205078e2598300801f0f3c00741e183c202960528d2f03c634aa017c2c1005d08262518b98840b23d4423828911e50796092853b009506766cc884c82d7053c022833d023611920afc4df09c62422047c87f144e0a24512400f806a003c26283d907b61b447338e3305a2375c16f85530956171c77889a0810b0b042d884ad005f131c7da85391731003e007823707b200d420b8611058200bc63b80850bf63de471d816b0712050404785150b8238e2047c0891c85021621484ad0c0e3fd423485ad018e115a017c00f046e0f6401a83db0da219240af808504ba053c70080ad1bae0b9c01788870c62292a042c90d10fe1eec2868a1e801f0f6401a8611004614440078511011638d2007c3d91b420b0411b842918ee023c06180cd001e061418286cb010a062a0b8cabd138d00d61e781710c1e00d4065819d06f2081411e860f03ca2a5c04c8a6c83cb08f430782ad080a0ae403785170aee0f6411e8de7071a07940f18edd0962350c6df80b91d5908162a18fe51456026450d419d82e200d430784d282bf057c4884171879e00d42028171033a0de41be8a3d0ab624fa0cec035080a05c40ce83750409057e51d88830f7e143201ec045081e07640eb81af007a057c0194205880a107421886d10d6e12cc488891510960b9c4878eb7121a16141218b1111c906762028171083a10c4367819d0462055c259419d880a05c41bb82f7006a0f6420e84310da21adc367819d0432375a0cec93f12a62164173828c82e3032c01a819d02e107164578abd13e106761bc837d158505c61ed86d50c4a00d41ec80cb1c7a0b446eb819d15862bbc17381711525067671e8427033a38d40e28e370a9a38cc2398e891f05071671a8e3d0a2e25c475f8558833b154c2a48e331c6e3c8478141719b42380204bc3db0d9e1c4c732891b146a3d8c4ba8217144900d61e78405019605c41788205006a107421886cf0da2055c32480970572158204bc41d08621b3c0ab823d0c1e109c0378517205a397c2bb8ee7095e149c4734035847a183c24c840505e2183c156803512162174180864d0c96192433a86b90da210c41ef82090546025c0d3823d0c1e0ab420280ed16620e5c497858506aa02642f485e7038a40b4370814711ee157405c807d03390bc630782ad04620f8427f82f10af212ec36e829105a508161e781710196183c71e820507b61b4432486cf080a08f4199815705c2158647c8abd10950b8615c82e10ac10cce1ed86d10c920ab42028301006a1262180c90b157a2172102c60f04620e4c27f86e11c9a15e406183330601055e3898e65084e055c7b1820512e90dd620e835788661b3c732842702ae1d2c7b1820587ea0dd20b8c20502e20d5c20e840508661b3c29a84b3046213d627a890f0132243227ac2f7127202644954171840a05c41abc3cf06fa107420284310d9e1b4429a86490d6e246c1bb895310b2065c1ab828d8b823ada0b8c205083a101421986cf0e2614d41688171076e0a3415c851282e3081420e840508661b3c29a80cb02e212ce202841d08661b44324844505ee23e413f884a888b241c55e885882e3107421986cf0a6a05c4486841d08661b3c29a884b0da2192448a856d032d05c620e84330d9e14d415682b905ee0ddc0b8859f0a2e24e46348ff512560af47da80ff069a090c00f80450889081606582ad080a0814259837d12ce297c1e7803489670ab420283cf09ea08c425944f5880a15f401a856e896712641ed86d10c920ab401a885d12ae065c497808d11ee01f42b3833d0966053c27a80490e4500d615b80350af6029c370420581961014102837d12ce297c1e7856a840b032c2b88231040915c62be83cf0ae115f652f891f13a6224420f827e8ae310142b5856f90ba242c0e18966840b032c102891f0f9a22442868a4c840b032c20282050da219241e7856b10ba255c0cb892f0adb023421d84368ad70adc2404565809220d21c6cde703ca078c6a1838d1b7d15867278ddf03c607942bb8dbd1a8212ec1c644999472) (ReplayFast.packedGroup 6 0x3c00989490a32409c037401380f6003c00982b915960f1c829904d0b3e2a7c07b80e080270c3c38d86590d52004a070c33b14e501ee731800f00f6008c1e7894d083e08f455184310da202b401a809914ed02b653b82a9048622c4461407b80f6003c82d823d0a8a252c30789310132248a03dc00f080e107403d83cf086224c4368892301070aa412188b110a101ee203854480471004011804d8812230a01ac60f0c1a2b7a011c1492085004e20f82b7026a04cc21880a70105003e007837d006a004c0118a5d123606f436883191119008e009800f006a008c7318a61123e06f436883191121008e0098035080a151420e85130862243c18286d08027004c007837d006a1014011804d160625941e782b70902365455c404d86fa00bc026806790b23acc4a9404d856e0f3c20f837d080a10c424086d11b2a0c64455402f86fa259c18188de8047004c007837d006a101415c80230a822592011c2b9083a0df420283cf08621b4418c852d10b1004e007803506f210140098023047a398c5628969079e2aec82680f7009a2a52011c3cf057201bc28b855b12760dc4017892c8027004c1e78e630046010e100885c805f08f40a880988047398c11e8379080a107c15b904d0af610c407b80a70da20c6445b88af11420dc41458099008614a4033807d0305004e1e7841d080a10c43688319080a08f42ad884f109a038404c400f801e00d40098237004618d43688e670409003e1e7800f0046004c01a83db0da2399c49d802f0512137c8188852805f21640188952801f008c009803500f60f3c0118013001e00d41ed86d11cce029436a86250da2192425685171b2a16c4154833b005e040407f807d08c205ac254844502be1562052c92d014a2d24495407b8c220f3c146402994c21b0c4e94023879e008c202841f08661b44733803500f608c40148a370d862722014c07b00520b446ca4029806a004c03d8231004600a203dc023080a107c21986d11cce004c01a807b012f28dc51a8289110101ee0118405083e10cc3688e670026003c01a8097085212b46ca80ad01ee040407f8ff7014e3d4c1b7834d003e01ec06a82cf008a3d2479d808e815b16c419d808e812f107c308802d0132025a011c023080a107c21986cf1cca0adc1c080a70266020e07b80ac8047101415b8013001e0c1c1ce8023046e020c2408c211c4a0d146de4023801e004c04180230852107c20284330d9e399415b813301ee0e04053818506e20fb42408539076a050c27c8181097230c483d8ec68107107c20284330d9e39942914023883e101421986cf1cca0adc09980f70702029c189842706e20fb42744013801e00d401180130a26020c00983db0da2399c11e891d123e243436184290f420ee447c884b02ba2f0a041c013080a107421981e70da1008e1e78035001e004c01183db0da2399c11e808305523a544b4885d1a8a255a041c01307b61b44733892f03260672011c3db0d9e1c4c01a800f002608f4202841d05720b842fb85170046020a0a8c0c70085008e20e83db0d9e1c4c15c85f70a2e1014337859f047a0b840098023020203fc070841d07b61b3c38985f70a2e101433786d11cce19240ce892d0a2a213424683711786186405a8b8306b6114a011c4270929004e1e78023083e08f4009802d0c1a36540a8402d880a10cc3688a6107f2274c15582de8027008c11d8405083e10cc367871312ea167c7328f6301ee1bec05382bb00461b4411e833b0c9221fc51382a70c6205c45e18013011a00b406a4023880a107c21986cf1cca0adc1c08133014e03dc01180ad876e3092011c405056e0e04053823d004610a430687a1077213e46ca84b505420d2c2bc40238496101412680ad0045093620f84330d9e399415b813301ee1b4411e824d009b02642af804c849b399c54a88a11a8a2a02125c41f080a0d5a04bc405083e10cc3688e67012e289c144887e83cf08f4324884b123a2af448684f711f1003e1e7800e82a30544154823d146e079c74a849882a3092c0a8890c849721fc0c9817082a3054451c41e189f62d7a0cec92d0d8623ea0c9c23d05563a52011c405056e0e04053904d047a141427c8c2d0999003e26983cf0046003c01a824b121e00d40078023033a092c11e81e105520f6c36886490c1a064a0f0c60d125d06761258405057201bc28b8083810608f40218ff5018e13b40f04083925a101415c806f0a2e0ddc2cf83db0da2399c11e86c3059e067405288fb0b0a018c0098ff509ae260c12884b102723ab4126844701060782125c60d015a28e4056823b946e079e1ed86cf1cca3d8c37d8057080a0aec0379053091e1b44733864901f21ef4272888082a30f6c3678e651ec61bec02b8405057601bc829848f0da2399c324887f0f7603e42728a26815b0f6c368860d047a01441678a67157622bc32483f70389014620282b70a560e02011c3cf06660f6c3688649001e183411e80350046014405682a90326038620282b900de145c02180c706e102b61ed86d11cce1834202892d0d8623ec49780a5055608f41bb82b900de167c28b8ff5002615a42388e5905d50296153884c80a3008c199800f0c1a101482680f7009a263c1ed81570d9d013615e82431906009c033804280470ccc1ed86d11cce0af4007860d047a00d4202804d015a)) (q (ReplayFast.packedGroup 6 0x53448189cd02d3086411e860f0819053611a81438c1e02641e98a7901e214ba014c23d02d9008e202800f004600a4016d087079e10c43678713115e220462588a68053003c0118029046a1014843802d079e10c451c86d11562020c49784f712d100b620283cf08621b3c3688713005a02ae75e80519896243a016ca31155e24d418c8050804710140078023005a00a6202908701560f3c21886cf0da239943248e6706022af40149015141d02ae20283cf08621b3c36887130c92399c55e80ab1d7a312c47c40ab957a0f3c2028903141a27343d582bb0af640dc4ba80ab01f2168c2724023846a10140078023005b00b446a889101062172016c02d10aa212c04ac3c30b4a0dda016c2bb08d622241e78377209a167c07b833b1131008e0079087080a008c0168969039e10c4155892f07ee1b42016c00f210e008c202802d079e10c4368831915f62984041c2b708d500b600790870046101484384330da20aac01682b708d62a24025c3f715f5008e202802306ce1b3c3688713004a312c48e84f7121900964ad84f7124d008e20282bb08d60f3c0b4843120a640dc24786d10b3e168407b80f901f61924733833b150e1f7404a400f801e020c012802303ce2532011c083001e02ec11283cf004a008c20f84310da2399c0a1800f036a012c4518aa30b3a182c14a8aa10d222792025c14d04ce012c46141b5879e008c20f84310da206d454f4101837a3a6402d404b801a026432480230096182c5008213159d012e006809905521924308824b095a0e9c84b831f020202340258f3a84cf22547338a77092e29d4348877513ad06d656e88bf14e6125c154824311622b6a041c41d001e0894012826710a2248c0da8409079e145c29b853d086224c403786d1010609dc324804905aa04a2133c02504ce228c204854484cf0f3c20e800f04ce009445c84030a89099e204835f0861093647f82131285092e4ff887506d6275a041c6d10d9e09f4041894a848305540d1423b80fa03520e5c147039504c60b98fef04de03dc098828e840b0b4413e41ff85863c320f3c53f036907161be863480bb02ec0ff404d957a2782017c6d10c920712012c02f001e050c026802510b2216c00e8f6510b900761e7837d044a101420e842d109e1b3c38980bb108e05cc02e8207003a0baa012c225004a079c102823b06fa18d4368864905c60c0211dcf6512cd08164b2890906fa081455e41e7804a079c22a800d125d079e01281e6840b1924368863483cf3e9c4b44025883a00940f2893904fe23f20f2c00d1241009620e8225080a04941e784310d9e1b443898649157a06144718173007e167c2f88517004906a64b2827f121104960068205125901360a1802f001e0894092804d035222b417188ae835308940d4849710d605cc19a8297036206cc1758f250b66228408080ff047506a620f82bf11c223746ca89f70d9e39941c88868824b107c0a1802f001e089420281a903ce04940f283cf08621b4432482e30389079620f89ef04fe2ae2092c41f080a07942e982ad092e0f3c21886d10c922af405782430482062c092853b0096040478c42418486125c0d881b312ee1ffc01f810101fe16cc11dc349003d079620f8405079e10c43688649157a28644f085d5095a0e9c26382a9048601b40fe81e504cd079e00781e7047611540068a668477003c0f38fa71575079e00681e7040b02ec00541e7829a2a520d4c225057e077c0d486cf0da239943898be50c923d8c4ba81ab157a03dc2cf81e7067627b43cf837d0a1a279a0f3c9df0f320df428689d88353107c0c0419d8c1e3e220c9c22506bd061655e88fa830310141b34171957a02bc50c816d8c1e0262026c41f0a6a107c20286cf06cd00be0078143005e08941e78fa702d605b442c884906fa01320b6c5d5057e06f43688e670d8621ec438886f09be365425682430552008478f416b879e121c0af890706fa05b4144415f854e121c20f81bd01421b444ef83af13d900be2ed81430c22003c11281df073a0f3c01786cf0da21924733815f0d8605ac070884882d718c414480911995057e15586f70196213404c884e805f101421883db083a00ba0a1c00f017614c41b840e1837a1b3c3688e670d86038443e4091890e06f404886cf0da2278c3cc8e650e2619247338f631faa25d407d80f9091e1392070c27d10e1024675982a7090e047c1e785cf080a107c0de86cf0da2192473386310252366430c809106a6039407385850b0e136c3568685070e0c5c0d4824113e20aec34440cb83560afc5f2800d114102b615f81ab1fe5021611e83e109fe24bc6ce858f01a215d203dc167050101360b6805a80273a6c109400f802641b400780131226107c03d8a43009a291c1e78431145a1b4424b8e67148a016c4e58a1d055608c42638085074e05dc0a78c1d02d50136007801312260aec29683c7147d004e0078013015a100402682f9208502b6009800f015a2534065894b092e24c2065c0ad001e250c7598850815b0f3c007807b00260384815904d014e03dc05683131546032c55040ad883e10c4368904d205602ac0548e6700b6192400780ad0fde0b5c45140ad9cce016c32480f70026003c05685b106761f5416b889481c32b741e7904d153e03dc2d880e08027004c2018409001e22e2009c2b900f6) (ReplayFast.packedGroup 6 0xd601a80a1003a0294307802f015900d6050801d208600d4056caa3005a24c201ac01d20860294055802f0486116436882a9116200d4016894a8157230c0168850814b11643678e65124607e453b40a1801e00745698423001e0074048c94505760f3c82990371536085c537408f844a124a012c23d017a0e4c27f83e102160094058403188c60cc2017c23d0131009623a8578803b00740178025001e0244018860b080a0f0420d84310da2192404780a1088a0df405540a1878203f4305809707a635ea04bc2a9020e0024121804d1eed023e11e80be8063007401884050782106c21886d11cce1b3c732808f162a029c106840508d609dc04183c1083610c43688649024a057c04b408f811e05ac0d44097957a2742048c02f004a0074731801d0122182c15482c1001e0f3c1e98c970856033c5e786030bce14e4299817f0a1e0a5c23f8256812300740078e63012221540b5895a812302b41be841f01220fe413f88d2812321dc0af8a0c80bf02ec1108173041500be012802f01e20074007860b014a017c045c23705c5013611b8edc805f1014007801d1cc600bc1e0841b08621b447338649012e11ac13b804d113a028444f404d809a022c30c402f805e182c0788091014b0f3c0a1409187ca2262017c927015a107c4fb86d10c92399c017828907f5023e42486c310b500be02688d2804b009400e8fa704620074171802f080a0f0420d84310da2399c018808f1272024442740319cc60072017c231003a003c73182e3005e256442a895b06fa00c44a74097880a0f0420d84310da2399c052408f880a0f0420d84310da2399c0418096805f107c0574025811e00340478025080a0f0420d84310da2399c121801d04620b8c05f811b005e216442d84df0bba2f34423402f880a0f0420d84310da21adc32486cf055e0fdc0178954823710141e0841b08621b44235808304ee046c092c88f0142223208dc64904860abc1fb812901ca09540a7897e804b023c00e800f04620b8c05f80250302107c0984025880a003c3688e67024a0f3c08d904d004a215208dc00f0da2399c1218405021e046c46888d310c6137c10d8b108237192415783f7024e26dc046814f1622046c19e412594a222241448a52811f023c7d3801c811f0494202841b078210c43688e67003a1154155840504623a5404780830149049600e800f0249050e1e98d64805f047c1c28e57032e03b40174131838a2562092c927083e11547318a85150e13ac44c40e98486053c12a8e791621038630d83ee8197283417a8a02805f0e5c13c80e880470cec140800900da3c8c7a0401d8046007401740ab87a638f2017c405001e421c05583c108621b3c73286bd005e217423580fd010622bc15a8891044a21ac098859f07522332017c405210e02ac1e0843101960384533800d005d038620280ab1472020c49e40cb880a421c05583c108621b443248abd1cce032c0ef814305120384092830108d609dc72b8a06824b10141e084310d9e399400583a50249050e549800d142d032e202908701560f0421886d10c92032c1be81430afa020c0f14143880a421c05583c108621b4432482310286247c23582771cae29320a1c2ab080a032c1be9087078210c43688e67010624bc12e80990286002421b8ee10905050e12182bd051609c425285b50b1e2c4421b40cb92ce020c52f40aba10e10144ae8af911aa27dc13f86d1141e399c1448ab115122bec15e800d0486295415b83cf206e03dc1458271094a16d42c78b1113710076011800f083a101406583c1005a10c43688649003a02ac49c8abd06fa0bdc47e81e5121d0076202802d028621641be82f7003a212a0a1c405083a0f0421886d11cce19243678713005a2af40a18289029a049421082771cae24020a6c405083a0f0421886d1005a1b3c389864902860df417b84210a3e24520a1c649088a24ac0068c4b1235032e20e84050196234442a837d13ee0bdc36788891cca1c4c11281bf114e05cc43140cb883a050c1e780ca828710740a1814d13ee09fc0c98903001a249a0a6c41d080a25640c983ad0861050e20e840502860df44fb82f70d9e245c732874b07763d8a0a1c40512b229441d6904d06ee03dc2cf833b1509038654a8a61001a2862065c935080a10c43678713057615ec7ea8aad114e029c28b837d05ee09fc5188f1d13d102be5578aad09d6229a056caf711a2121c5054091851224ea011c023001e02441148405015a235442e88af015e0384470860f01322282057c4590d9e08a406540ada10e08a420280ad015e0f04016843110921b4473386c30286216a057c85501c2234c453860f01322262048c023012208540a681430da2192455e80ad015e28641d7802e829b08543688649157a08a4202802d015a23f40c2824305520264458860f12110246007809102870ab40ce4091a10e077c20280ad079e10c43688649157a240c0488a0c8157213c016c2bb08d500a61e388c4804710140078023005200b4042c23d0c1e0ab476e40298046003c202908700520f3c21886cf0da219240558a391562020c180860f010902ae38980ab146205a449a4029a10e10141e784310da2192455e80290286176c202823d0c1e05c404c8085010628a20a1c23d028500a684383cf08621b3c389814d1d7a312c014890c829b)))) (q (q (ReplayFast.packedGroup 6 0x274204bc2a9082a182c26481490bd6025c1e98d7b01fa28c40b4833a822f212c0a68117123905364258409079e105417c891f083a10c43688649122a212c0cb8213011a1a7c47c403d880e00f20a5ca371392040451a4027804e0a2a08bceb3122903be0e481c706c9037643f82f5143d034e7598a7c816f138403140af84262862055c327110d027e116810a80b30c9c50f403d8806292a018c4070812227a012c517070500665df8bea800f001c19180ae800f0c74194832b19d1000e003808b0005004606e8f0a8017027c5ac4003800e0064008800b0006265a005c2310566053c16987230d2a0a442c78e7d0016103a008c007000600644cb82310566053c21d843d013e004412280ee802308c421d814f1622045c2c78591035e00cc005c0cd195e3e62001c019000e08c404c8455004a23c400c80070566002c1188099004a090c00885910bca16142e988650062056c7cb89a708220af44df89af04a60f2c07681850c921adc1cd8369032e0d6c00182e880630af4018864717d626fa018c0070462075c0468197135d004612183171ee23b84077828b067600447aa4025848600c408b80d31621002e2e9821d001639d405b81628033299401282bf000e06ac0ef82310566174c0058019016e058c055814b007a05f40a68c29151d0096532800704620acc15e80250c1e0b4a012c02514462a2c54789291d7a14645418bef00b23f52012c0070c1600943814141817603d41034125884e0ed41fa8389028231a2067c13901a2130a045c0a30d3d0216051832c800f001c2778085000e022c307802f13d5022e0928085000e183c0c98647005e033c0458157126d049604280070c1e00bc454408b8bde326c0838b8907a616e46bc83c30115033e00380850c1e00bc55b80cf000d02ce059900681930a1c0644119884e048c04e40cf847a0b8a045c42f07a6326c5c48d78810b29940428007800e2acc067800701162bfc50888d712be05fc12940cf800e2a2a045c007011626ea01ac24320c612fc3da849d0501001e0038035120a28544f580cf044625ca067cebd1412273c28c8fd717de016638d80f70cb2148437d403580b224dc02c8035019e06044784035800e01644b189190a3239c4108901710ae24dc15181a7057a00d4323821312a100d62e887130cee1a2401a85f2819f24a402cc059000e033c8098119024a109475e8aab115202ec33f8aa50a2e3aa41094125953a22a455e8ebd0c8e055c5554059819e0464092842514663af410881a70a3201645554119800e2adc067c0cf044a0464111827d0c8e219410989ae823304640678007137e060612187ff044a02ec19a8fd9036601241a48ee1062d033e08c8181019e094c3248ebd033a08444458213149106760d48213084a29240ce8ae08353109444588cf033b069c28c805982e201620cdc0f70e320a2c33c8fb8819f04640c08ebd04a619240c9888b0422033a0c9c213157a2b22067c4251116233c0d38519019d060608c8243057a001c52d8211034e39c446d81c315b20604323821315d9060652d8e6503d61b1c0538eaf15e904660038119151e1c0c44d8a7b0426081432341198e06064c20a8007151e060416880f106d229ec44d80ed068e3abc05380b50172030c06386fb003e0d8c32c82f30e360f641e88fd51aba153c08c419394e2288c0e1889a8303060428c8bef01fa2a0a0c2cebd1369060675e8a4e819f2fbc2928058800f001c067860b085205642ce81259152049454e40cf85fa001c1ca82c10c160ac42158fcf019e180c29985e7168a143a003c3950562090c3058497009a0b8c04b8225208e0cec7aa8011000e413a0bfc64904262ba20b8c0a71d5d05b621580bb1eb105ae176803282d313cc28180b082bf140c22f414d923207fc49441438bca1eca09ec1af181904ee0a0860681af0b147618fb50412181a00cc21d03560b1c159800b018602dc00c8e8103a6052c20780d702fa06e2098c13f071d04ae0d68fbc824b27ac0e18a32823704ec09e868880e71464039410b829e39f423281cd02c9034e0d780488183087474040bd817603d41b840af9c0638cc1928cfc815706ac16182fe8063053c0bc8f990336033424e82eb1cf90076018801d001e416c54d88a3153224c422c80ed08d61b4413b8f8a814300c400e8a62806b167c13d40318062028401a800f0c16026422a83cf07a6025c0698c448143007444a8409006200d400e800f0c1629bc49180830b3a2872048ce63006900c6821800f003a00d404884590da2399c0188243014202ac460885100b6020c43a800d110902ae12182a908b21b44324801d1162252c23582771cae2b32050c2a92086116436880a1116222fc428860d1f12020c44240a195b6252c3068f8901062912018d043001e007401a809108b21b4473386490d9e3994491846b01062c5413b8a1d014e00c453980a1025629d4046805b0bc603044eb40a1803a2252018c2270061024656888bb128a107c0504035801e007401a894d15a6230c204821508d61b4413b86491cae2b3a01ac035003a0244057905b015600b422c86cf0da21c4c324830f1246244c006824c815f252445f80ad881200b2048c01d001e108c04840a5883a191c32486510e261b443888fd51f3610ca050c2f5158d00d6050801d006a10244618ebd10a1) (q (ReplayFast.packedGroup 6 0x12e0488459005f1b4432489551212084c42d4029803a0bf449d400f801e004c014802f1cc6421c015804b003a028c04f850111a623545f180a1837a022e1c586ce809700ac4ad804b10a900be009800f0052022c0158e63005e007404fc2b7083e02841e784310d9e1b443248e67013e18c430c8d99011a135c1f38be30715027e81b80f715f6414c1648aae805f004c00780290056022c73180a110ee1cd446988d5079e00ba045c8550056256c11e80bf210e012e17a894e8053004c00780cb0116027c20f802907aa2bda014c08b0462027c20f82a9003a028406e802900960ef4187871707ee417a025c43109aa012c368402991aa00a426a40dd814208c415b80dd079e15ec81b80a701ee107c05084310da20b0411882a907ee0b4c1a3842b155e0dcc2fd833a81bb0d1c21583cf0af640dc05380f7114e0dcc19d85fb0131022e045801c8197004c007809f083e007406e80ef01960aa407983ad01e6102482f82a3034e0adc09085cf0d221c14386870f0d1219d421a823f0616317409440f3883e03cc1d98af681e7102420f84310da21924733805b07e503be06e8409082a03bc50583cf09aa0be450740ef882a037420482b7083e0a8c07983cf08621b3c55682bd04860be45f580ee81e7105417c82a308120adc077842f09a903be204841f079e10c481b86d101ee2ac432482bd048609b419d8129094a18ec16a40dd883e0374468887711a6016c38786a90789037615b841511a221dc0d3821105f2235428c830f114e066c5f7409f803a256406e895b01de240c0518855013e23ba077c2a910aa03744ad82a7034e084434884e10e1a1c3c33a84350382361c0a380e51eae24d206ec3cf082a215420484d505f22572012ca19004a21f205bc85d10b2423c26a402585ea281a007c02501ba004c15b83cf001e13bc05b40af95e202bc47040dd8026025e04b83cf001e109c06d80a70b2d036e15b841f026a15ec32c840908061c6c4668fd7119102de8208084812f0f3c007842702b2410415b808582e215ea033c41f208210c43688649154e27bc10988ac80c70294094402f854a018a012c013001e019c731802f00860f3c2778091004a061a038c2a521160c9c2c2885307c624ca017c00f09de02444b483cf030e24ec28b802f02a219fa033c08500ce021404b80b70122036c00780b7079e01c475989010146027c476407185820244154890912aa08c4051829d01da3abc1c180a70a2e14cc22684430b4e2dcc0988125034a161407b80dd08620f7c1cc86b50d7619dc3228651023a395c038827711ea07d40a78e7681bb069407686cf0da21b4c33b86490d6e190c72b8eb7023a09dc172807103ea03bc73b88f481570f3c05540b7801e0244154884910b60f3c11880a3053a135442e82c110a6163405b8eaf0706029c28b844d048e2dcc0d280dd08620f7c07984d7033e177438581d102c903ce051833d108d03762c686cf0da219dc7338d6b0bba09dc2aa81f0816f0f3c1ed86d1108e399c667833c812f021404b806780ce259204bc091012e02dc06dc3cf0156135410040b790b621741e782a5016d025e04b8211001e036c02d87050e1e19dc21a88731d5e0e0c053851703de059c263893281b708444aa82130c8e19dc7578383014e145c0f78167098e24ea04bc211036e003c04b87050cee3abc1c180a70a2e07bc0b384c7109d0216007841501b60374042890681bb036c00784150292174c21383471d5e048c05c809d1d9a14241e788491216102426a40db801e10540a480db12ce21641e7841d081210c436886490426254a06dc1a7001e10542e98211084e0d1c7578123014e02e405a809d003e3ad402382f3079e0f6406d841d1cd5036e42e8957128203b41bf8d5c8157259426a896880df0c9c4a94063834e173c15b841f024210c481b905300de018c36785a30b42146c273868907de036c30d40a98812100c42940a1880e0efa04bc84900b6216a048c40708062552039c4e1054a01ca040c0a303ad015e20482b7083e40dc2bd843100ae02a43688e670d220b6202cc40908062322015c4ef0121004e009890d083e00ac5108081144e101c235827700b10206009890d1d7a28a417e80a08057004c486841f00560374513402b80260f3c050890d082a052451482bb10fe102401e401380260f3c00e84ef0552398c04b84090156107c21886cf0da2399438986491cce00ac15e824311622fac530402b947228dc3de86fb1ec63f544ba86311b0e366430c808101f603e426585a10b4600ac2c583e8815710241e782a9123a247c20e843105ba243a04bc84b1102223c44882bd048610e40de403d81e62f5c2bd4013803a0f3c08b841f007a004c3088097057a090c04c82310156223c530840917d63d9a04bc181146d004e00e8415010a107c1e78013057a090c04b840908621b3c3688beb0c92274c1098a4c812f107c44388910872063a009c41f079e220420484311392004c517403d803a045c1e78097007902ae0de86d10552052c1218168807b107c1e782a9007a10c4368814d046205fc0c083f7015609dc235903709b222220c0ca2f1d6622020bfc41f007a10c43688649111e292c51b8e5704ee11ac81b84d914a505361e7841f007a10c436886490552052c121814d02d322c4446810110d905364478a4b0426) (ReplayFast.packedGroup 6 0x2412054c005140902960028788814300144da409d800a262a04dc00512f9025e0028972812b00144784093800a265a048c0051379023e00288788117001446d4087800a22d2042c0051179020e002889a80e300144634067800a26fa02dc005135d0166002886480af00144d3404b800a267a021c005148100f6002888a806f001452b4033800a235a018c00515d100be0028960805b0014560402b800a2b62014c0051601008e0028a14803b175c2ec8032802f0a147c84013893601c2007c929000b008c007801d000a02dc0098029083a005c007801d000a13bc04980b7150d005e17a8005012629e2002c013005210740028017012a24b200bc0050056004c007801d015a23ec1518927042a1b443248e5712490016014841d0026003c00b82f503e629f4009841d05ea0a9c204811f001e077c02580a501d6039c31880050e0a016c4ec4017802e00ae00e80e9001d005e0098409005200b420e801d001e077c54380ad13b600bc00b8a788053004c018892f083e02bc0188029078e2a02014c0130062003c00e8a95015a278c1518409008603b4540401380ae213400988990062228415d801d012200f2009c031011d00167328004801f004c01b841d0056003c04d8037083a00ac007801d015221344968925078e03b426a8029059a24aa01bc02b001e00c4497402b8026003c015803700b2007420f82f5080e00b453c84270141016601b802b001e101c016841f003a225c0418898806f00ac007808b083e0bd40188a80805701640438037001e024c00e841f00562a1c0418a7e806f1024007803700ce29fc0428a9080cf007420a85d3001e00c41a3809700ce109c7578123014e02d404e801f01b63ad41e383cd05e629aa04bc40914f20214542408780b2003c04b80930062021c54a80b90039025e0078037012e021e0188a8880b3003c0458059003a024c20f80871196020c4694087803a024c05c889880b3022c15b8059010e02ac4659041010a2372055c427003a019c1a380310ba610547578123014e02d404e80db003e3ad41e383cd05e622ca043c8d1010e231202cc02d01fa093c02c408b801e00c44504085878e1352041c017084e022a02bc3c7112d00c6018816d003900de2048082806300c417e801c8063398c00e800f002600c402b889d109a227c20f8083056e226403380f1079e225c080857b0b1a21bc44980a7015608c4051805106d2035426b8037003d015e00e8e63010a034c1e78eb3124a1f6402b4085806224b404182b7079e021454340bd893e09ca032c065020902ee28b827a817310542e984fd068e019c08c40b781760c32056c0a30a120acc06040939cc6106c0498023015a2284057c2f5150102b620d8407004600b404dc84d012b0bd44924093804600ac496889f015a2a52048c403112d023e4268ebd114101c61618fea806b0aa401a404984be012201bc0371ec101be221813080cf02e475740638026288a028c09b0255012614b82628087107c05b8430805f1b3c7328f630da2192420482a300de425c04980d91cca0484002c5d10576046c002402581623ed2002cf63000a1bea011c00f001a00741e78043005e008c007841f080e10c43688e670d9e13bc11382a90092090c05f827d1162009476588cc8093107c20384310da2399c32486cf0b9e13bc11382bf00920a9c17a86310c3236644f3808d09ae139c26e858700a22aa45f183f080a31c4c732812105762f947b18fd512ea069407c848f08b603843444049883e101c21886d11cce22942c6804880870f3c0178023001e089c0288243017e101c1548043083a10c436886491cce22c4038884880a3213c7598932805f008c0078227017e00bc01184ef001e089c028841f20820d9c36786d104fa19240574051805e008c27783cf00cd00be01184ef0046003c15f802f17fe25a2017c091079e107401784308097101c15380628047008c00e40298812400409340238046003c01482c3011d00a6007816d01de008c1e783d3020e35ec00782a90052014484383cf208210c43688e67132a03f402540518046003c20a85e901ba163c05e4023801e05b40114049a082019c8458870804703bc007861105520afc1128415017601240118fd9066a05cc01f8c830c7601447708f72809302ec06e84150b72025406f844b08a2012206fc14101ea05d40b54095812a0dc40fe80f51ea62dca011c24305523df42c780230b6a05f414580091eed008e12182a900450126024824701be1592077c00f01d302ec75740dd887e11040af4095840e080c29e8537052e0252025c8f50096238a065c24303fe000412b40b79f161b42003c0071a0102ae20386211de1027e03c8240812b050c09b406f85461024094405182aa3dac0b2402985522e92007c00f0026007401482b70d8e020c32c871b0806102482082fd18962332014c01d005213bc04884590d9e1c4c028806f1896010a037c09512d101467318029855200a4028824300de101c22c86d1116202da037c029003a02a422c80b701561b3c36887130c921adc62589570426394c188890a80a324cc11986cf0e26014449e40298552106c014840708b21b4435b8e67009601bc12188b11092214c074884680df24cc237884e8097016c152806e80530074154802905fa02444aa84590da21adc02580e911e9))) (q (q (ReplayFast.packedGroup 6 0x21a016c069000600c4095802d09c202a402580791c7101a672485c91c6901760ba8ba480b312e41ec404d896e00c425c847908ee11cc23a804d00b20d94040808d0016147402d84e10aaa02a403c858d07b2378a02cc04d097202cc23c847308ea12dc02d800b00b204c415581d51716030202cc2fb01ca096c060404d897202cc02680030235013625c847908ee11cc23a84b7005b0d940018f3d07d603341ec8087005a0aa430880ab01f5011602d807d1f0100b60168e151c7a058c681402d805a38340b08cec805b03d40168cfe807b399408f901501bd0066075811e80170414001800b000200f2005c0590106006404782ab009a016c005814f0c2201140d28f3b20d2189a022c019011e0aac02680dd0232002c1218b110c22161415b803100ba01142cf85b101c203f480a83c30caa195c3648e670c460f742e685530bb901161218b110b0a122415e8fb505020d3c07f806d02ce12b40228517067a135c7d880cb1d5e18a42ee405d8032023c155804d057a037400586110912016c15b8051085601a402e867b0bf619647da8281069e03dc07f806d025e007c02280a701a901a606e82b7057a10ac02e85170bf601ec0f6405d81ba12b430380e10b3e03f41e181228033037415b8119001600c42e78135057a0a9410881a701060aa412180191cca19dc5f586890d8e022c07085b1017612b200cc4e10ce61c141858c030bbd002e731808b01060164001824300ba046400c803d01ba04a475e8253011e03847338b11029e002c2c281db01ee0d4419d85dd0b6616ac26b8139067a033410f400b80a205bc306808b1d7a0384212805b1ec6196438d85f50b3e020c19d844f013e15a40054019803202140018119054a0374034800302323af4070842700e20e2c7714019800200f40d3800302320a9406e82b7057a173c731808b0d860064382406f81b2041403780af81da03ba037c105000603ec0a0817b002f0bec27080af00b6135c26f81010146005c0408bb30b0a0494157827502ba076408b81af00ae03e4214806f027e04ea0bec1890215040e60e810282f7000c03980ef016e31540414175850a3e120b7c2ab047105a601a809281e73acc0794165814e04bc7e481f4824701c406e8e5b01c102ae5c58f3a80b7016c11b817480b7016c11e803080b7016c11880ab09c23acc04740ab80b6102c11880ab0bc61c3c21a82371cae016202dc23700b502ae15382a5011d008e1ae812300460594055402d864a00b20b1c32100590586195802c82bf12ac016414d858a057a090c2a904a9012614c8048810308c4040406f88a201ba08ec23102c500660908018819f08bc067410d803a05ba07ac31d0059032e205841300e1006e15385cf00361a4203cc3c90059018603083a1073e35c203acd6d00c20e8c6e94047829a11b4023846d0a9615446f6401f80f201d400f40c59ade35cc2a78d7681670dec0164097813204da043c06b07b21454078814300e6358a03fc33f018a00b60438003005a3acc07a400b8462002a039c1690105009e12182bd004d00de01b811e80d3398c045405f85523d5a02bc41300e60592019c00301f500c60018033023a3acc018400180020274000800f00be000411180b4808f37a42a38dea807f184409b403b81562fbc01140398122025c02c848700ad001e1ac8364800300341548003000203940038281007e00ec0fe80390b0a061201dc007050205f401d833a800f001c135817e807305cc0bd824304ae16f406540078002000c112809904860aa400682c31906011c03485fb000e3ca4534800904ae18442fd85630b6a06842218160800f17ec1618c830006090c2d583ab0c2201fc2b18007018e00e410181b1089d001e1a18007090a11f2034c2250486000401d8047894216cc0348f2280030aa40008003204900061548f5700020894140833b02f605f4086818b03fa00ee0018243044a01a4154800d008e00047ab8259204a0434140820f031600ec65681fb01a9011e0018243044a01a415482c301660394791844f1ee200e402385850302083c0c2c091176601620c0c26b07560a7c003c341000d05fe12187ff02ea090c3ff80591d66016a0bac003012105c61298649042603a20b5ceb3017d05a607680be81d73acc07541658a323f5c5f78dc105b61c5a0afc0b104dd03160af831b03ba03120afc31b02be0c841848cf282bf33a418a8df882b3084404b4155800602b20a8c47b04ad044621f8ef4821f043c6a6811519a5043e088810f198d000614d800104a9012e2c680ac800f001c0d0804a829b0984236854f0aae3952069c02f01ba034c14480da806f00dc26f804282971c1c1b84149850e3192002c02d05ce03a2001c0050005050e0028fd2828300145c44137800a1c0a09ac005202d04c600289fa8257001456a4129800a39c2093c0051555049600287f2824700143d6411f800a296208ec00515f9046e0028ad68233001446c4117800a28ca082c005115104060028a9c81f7001455a40f9800a2ada07ac005157d03ce002895081df001455240eb800a2922074c00515d5039e0028aec81c3001446740df800a2bca06ec00510ad036e002894681b3001449b40d3800a257a060c00514e102fe0028a7a8173001454140b7800a2a3205ac005151d02be00289ea815b001450940ab800a) (ReplayFast.packedGroup 6 0x17ec06b40138022016c16080070026030c066809301323ed42fd804e8027016c000829d00220b04009815b002a014c1218092802b0004009815d0022016c16082af03b206bc01280928027003c00082af000a016c00181d702920544233401180b6003c0008007000a000c2b380cd08ca0a4c19e400f801e003400082af000e016c00180a3002239f40a7833d0522159c169801f08ca3074685833b17423b1a008c09300b60004051829d001a0abc00380050062000c04c8243057a18445ed842b01ae17ec0588507008d003e0288000801b0034000c007000a00c402d801309ae000c09580470a2e003c000816d00de00ec27080108027003c0058001006602bc17d4011805e2fbc014400f8006002c00c800500620044108800b000e016c009835d028e0054007809500fa068a007c0050062002c27081351d660bec072800f017d00560028031000e016c00b40138026001401880110422001c02d80030122005400bc15f00d60f646f04015800a00c4001802f0022002c10881a70546001c02d807d0342068c0b38147002a135c1fe812d03820e0c01e8672802b000c01782b7000a00c410881a7000e016c025851701d207b45c882128027001401880110422002c003805b000604ac28880391bd2057c03e80130386046a009c05b000a000c0958031002208442888df10016001c0e5835c8023002c00180ad1d6602a2007c00500620adc00d835d047e051c09040078026001c03d805b001e002c019810b00e202341b0400f8022002c00380050062000c00780e501b2005c07d400f801e01ec0c6802d00063cac0904011801e01ec0c680070552040c0c8805b0282004402080151a9204546664015801e01ec0c880050062000c2a78555021e0d6466a81151a9d004600580070006039400a858500210056007807b031a001c154810301ca002c12b80070282003c024801507a617042e48d78802b001c0018011976603ea003c00f00f6063402d800302e605dc00982430552017c005825701ca16145d9802f002a01e40038f2307a601b406f40078006016c009807b00160014007818d00be039412182a904ae16145d98173023e00c400a81550386046c04c8611074e12b40088f51000d0056001807b001e05cc02d8013001600140c6805f01ca090c15482570b0a2ecc08f802f056e0264308849f1f820af40bb802d003a059c08e818b021a06942d48fb5069e03dc7a884ad0a2e059411d4013808a0054002800f093e0bbc03d818d0322000c0788073028614546648d5b1abe355c0098d5300aa06ea00ac003001e01ec0c880f100e6050c28a81f71991004e00580cb0029003e007805b0046033426080c7002600140a54013804601f4016800500b6000c25e849b006a184402680130132018c0638076806b00b4002802300fa12f424d844900c206541eb806b006a01a4032814c806b0014018805b0282041c062400f804600140188003001e00d4016807d097a018424d8111007e01340ca8141020e0f5c0358d750a9235da026c00500b6000c30880c700ba01dc08b403f800a00c402d8003007e06543088df11be6151c6ef403f820e0f5c026403580460014262833700ea1b140018038801f008c002803500d2131419c80050062016c00180010516018c0ac800f00da02841d885b1007d01b607e83c31add01a6002802d00fa01a201ac023000a000c0368611058a00d4016807d1e0601840ca807e806b001401a809c8027008c002805b005a01f425e80610025013602d804d024d01fe137806584920192036c05b000a025a033c129026604bc7b18419014e165c0154057800a00c404a80a50136015c0334023800a016c03682bf05820af41658033012606640a380231f3204da011c00b000a00c4011811680db016c03d802d00da01fc81c8081098e0a0404c86f5010a02c2041c4d7099e008479d408180da016c03d807f207200b404082ab01060424089813d04ca135c0108bda8107016c04082ab05a601b403d807f207200b4043408180da016c03d819900fe40e40168fe901020b4c041808784da09cc22e81450dea02162fe8e5e810713440044081859e03246ca800880ff001402d80030c22025a036c00301f601b4005407b800a05a404e4079800a00c400181550422047a01bc005000600da03ac00500063bf2038c63309ae0162002c00b000a00cc036ceb301dd001600180051cc6009c005806d005e00a40b8815480db009c00582a9048622c4036825301e501b60058e631d66039a022c003016d009e005800302d602da002ce6300da090c0018001057a002c013814f03d22c440ed8045005e00a40748585000a2fac35a8eb6804f016c00180751e9a047415e8243055e009c0388f511ee207842c98ba10306038a03ac2bd04860abc18b8b95203e12245d080e317320cea038cee1057a090c157831700be2e542448edf17420ffc071406d816a000c28a8003001e002c02d80b71d7a02e4134806d0a2e03447ea87171786054c04e406d801e002c02d806d013a094406781390ad205e42d984a680db15d426b861902ae1c1200acd991d0e0052034c061017a12f2030c4c5005a3a2202cc22b02f90016002811a809f035403f804f009501360308074809715cc0238030805b12dc02d800300b2013423c847708e611d425c802d0112)) (q (ReplayFast.packedGroup 2 0x3c00680050062000c32a86591cce1c6c14480d300863f5c0154001800e0034019800b00020014018806f0012016402b4009801e00340028031006e137c03380da800f004404980130022016c160800d000e026400a84ad0012012c121800f00020abc002805b0006135c04180210a16014c0a840158bfe) (ReplayFast.packedGroup 0 0x4e001c002805b0006000430880988003001c01980010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26769 : (runProg 6 (evenMask 217) (s26769,get4 s26769 0) p26769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4556,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5480,Z1193,Z1193⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨Z3258,(R Z7741 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5103 u27 27) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),(R (R Z5637 u26 26) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2556 113),(R Z6612 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z558,(R (R Z5215 u79 79) u106 106),Z558,Z558⟩,⟨(R Z1788 u39 39),(R Z5868 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2776,Z6863,Z2776,Z2776⟩,Z3866⟩,⟨⟨Z984,(R Z5339 u20 20),Z984,Z984⟩,⟨(R (R Z2053 u8 8) u39 39),Z6154,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2934 113),(R Z7504 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4278 u20 20)⟩⟩,⟨⟨⟨Z35,(R Z4668 u106 106),Z35,Z35⟩,⟨(R u72 Z1233 72),(R Z5515 u26 26),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u45 Z2394 45),Z6474,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3331,(R (R Z7771 u99 99) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5126 u26 26) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1499 93),(R Z5678 u27 27),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5235 u26 26) u27 27) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,(R Z5998 u104 104),Z1831,Z1831⟩,⟨(R Z2810 u39 39),(R (R Z7015 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨(R Z1040 u92 92),(R Z5380 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u60 Z3000 60),(R (R Z7545 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4720,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5554 u112 112),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z7804 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u72 Z380 72),(R Z5163 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5781 u112 112),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2677,(R Z6739 u99 99),Z2677,Z2677⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5276 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1868 u99 99),Z6036,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2835,(R (R Z7151 u64 64) u104 104),Z2835,Z2835⟩,(R Z4183 u78 78)⟩,⟨⟨Z1117,(R Z5413 u20 20),Z1117,Z1117⟩,⟨(R u12 Z2249 12),Z6276,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7625,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5079 u20 20) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1400,Z5586,Z1400,Z1400⟩,⟨(R u49 Z2523 49),(R Z6582 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u65 Z446 65),(R Z5192 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5838 u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2749,Z6822,Z2749,Z2749⟩,Z3773⟩,⟨⟨Z932,(R (R Z5305 u79 79) u112 112),Z932,Z932⟩,⟨(R Z1971 u104 104),Z6080,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2870,(R (R Z7271 u64 64) u104 104),Z2870,Z2870⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1154,(R Z5441 u26 26),Z1154,Z1154⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z7667,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4451 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4588,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1198,(R Z5494 u112 112),Z1198,Z1198⟩,⟨(R u45 Z2333 45),Z6444,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3292,(R Z7745 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z233 65),(R Z5109 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),(R Z5642 u26 26),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),(R Z6624 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R Z5220 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨Z2780,(R Z6916 u64 64),Z2780,Z2780⟩,Z3875⟩,⟨⟨Z1016,(R (R (R Z5345 u20 20) u26 26) u106 106),Z1016,Z1016⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,Z7524,Z2952,Z2952⟩,(R (R Z4293 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4676 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1237 72),(R Z5520 u26 26),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2420 109),Z6482,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R (R Z7781 u64 64) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z314,(R (R (R Z5133 u27 27) u78 78) u112 112),Z314,Z314⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5692 u27 27) u106 106),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2628,Z6676,Z2628,Z2628⟩,Z3677⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5242 u26 26) u79 79) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1835,Z6006,Z1835,Z1835⟩,⟨(R u103 Z2819 103),(R Z7087 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4138 u26 26) u78 78)⟩,⟨⟨Z1065,(R Z5386 u20 20),Z1065,Z1065⟩,⟨Z2212,Z6228,Z2212,Z2212⟩,⟨Z3038,(R Z7588 u99 99),Z3038,Z3038⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5058 u78 78) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R Z7809 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z5174 u78 78) u106 106),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5797 u106 106) u112 112),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2681,Z6761,Z2681,Z2681⟩,Z3739⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5281 u79 79),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2844,Z7176,Z2844,Z2844⟩,(R (R Z4190 u20 20) u79 79)⟩,⟨⟨Z1128,(R Z5419 u27 27),Z1128,Z1128⟩,⟨(R u12 Z2257 12),Z6288,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7645,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5086 u20 20) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1404,(R Z5608 u26 26),Z1404,Z1404⟩,⟨(R u49 Z2528 49),(R Z6590 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨Z466,(R (R (R Z5196 u20 20) u27 27) u79 79),Z466,Z466⟩,⟨Z1734,(R (R Z5843 u106 106) u112 112),Z1734,Z1734⟩,⟨Z2754,Z6842,Z2754,Z2754⟩,Z3800⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5312 u79 79),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨Z2877,(R Z7312 u104 104),Z2877,Z2877⟩,(R Z4248 u79 79)⟩,⟨⟨Z1167,(R Z5448 u27 27),Z1167,Z1167⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7673,Z3207,Z3207⟩,(R Z4466 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4604 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1205,(R Z5499 u112 112),Z1205,Z1205⟩,⟨(R u45 Z2338 45),(R Z6458 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7749,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z256,(R Z5114 u78 78),Z256,Z256⟩,⟨(R u93 Z1490 93),(R Z5648 u26 26),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5225 u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨Z2784,(R Z6992 u99 99),Z2784,Z2784⟩,Z3879⟩,⟨⟨Z1025,(R (R Z5353 u20 20) u27 27),Z1025,Z1025⟩,⟨Z2151,(R Z6198 u99 99),Z2151,Z2151⟩,⟨Z2990,(R Z7533 u99 99),Z2990,Z2990⟩,(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4692,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 (R u72 Z1241 72) 96),(R Z5526 u27 27),(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6490 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3353,(R Z7789 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5148 u78 78),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),(R Z5697 u27 27),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2661,(R Z6688 u64 64),Z2661,Z2661⟩,Z3701⟩,⟨⟨(R Z746 u16 16),(R (R Z5249 u27 27) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1844,Z6014,Z1844,Z1844⟩,⟨(R u103 Z2823 103),(R Z7117 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z4163 u78 78) u106 106)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5399 u20 20) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2239 u99 99),Z6244,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3044,(R (R Z7597 u99 99) u104 104),Z3044,Z3044⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5064 u78 78) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1342,Z5573,Z1342,Z1342⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R (R Z7816 u64 64) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5179 u78 78),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5805,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u113 Z2719 113),(R Z6771 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨Z921,(R (R (R Z5293 u79 79) u106 106) u112 112),Z921,Z921⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨Z2852,(R Z7207 u104 104),Z2852,Z2852⟩,(R (R Z4202 u26 26) u79 79)⟩,⟨⟨Z1140,Z5429,Z1140,Z1140⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6356,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7654 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R (R Z4422 u26 26) u27 27)⟩⟩,⟨⟨⟨Z141,(R (R Z5090 u27 27) u78 78),Z141,Z141⟩,⟨(R Z1409 u92 92),(R (R Z5620 u26 26) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2532 49),(R (R Z6598 u64 64) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5203 u20 20) u79 79) u112 112),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1750,(R Z5852 u106 106),Z1750,Z1750⟩,⟨Z2764,(R Z6849 u99 99),Z2764,Z2764⟩,Z3818⟩,⟨⟨(R Z962 u27 27),(R Z5318 u20 20),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6114,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R Z2887 u104 104),Z7341,(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4256 u20 20)⟩,⟨⟨Z1172,(R Z5453 u27 27),Z1172,Z1172⟩,⟨(R u109 Z2320 109),(R Z6416 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R Z7681 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4492 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4652 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z5508,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2382,Z6466,Z2382,Z2382⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5121 u26 26) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1494 93),(R (R Z5673 u27 27) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),(R Z6652 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5230 u79 79) u112 112),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨Z2796,(R Z7002 u99 99),Z2796,Z2796⟩,Z3884⟩,⟨⟨(R Z1036 u92 92),(R (R Z5362 u20 20) u27 27),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7541 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4317 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4704 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1245 96),(R Z5531 u27 27),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u49 Z2490 49),(R Z6538 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R Z7800 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5158 u78 78) u106 106),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1568 29),(R Z5703 u27 27),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2670,(R Z6708 u64 64),Z2670,Z2670⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5254 u27 27) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,Z6024,Z1864,Z1864⟩,⟨(R u103 Z2830 103),(R Z7139 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4168 u78 78)⟩,⟨⟨Z1107,(R Z5407 u20 20),Z1107,Z1107⟩,⟨Z2243,(R Z6258 u99 99),Z2243,Z2243⟩,⟨(R Z3048 u124 124),(R Z7605 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5069 u78 78) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u92 92),(R Z5579 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6574 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,Z7844,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5185 u78 78) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5810 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2736,(R Z6798 u104 104),Z2736,Z2736⟩,Z3763⟩,⟨⟨Z925,(R Z5299 u79 79),Z925,Z925⟩,⟨Z1940,(R Z6070 u104 104),Z1940,Z1940⟩,⟨(R Z2861 u64 64),(R Z7256 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1145,(R (R Z5436 u26 26) u106 106),Z1145,Z1145⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z6376,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7661 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4441 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5097 u78 78) u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1472 29),(R (R Z5632 u26 26) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2552 113),(R Z6604 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩,⟨⟨(R u12 Z513 12),(R Z5208 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1761,Z5859,Z1761,Z1761⟩,⟨Z2772,(R (R Z6855 u64 64) u99 99),Z2772,Z2772⟩,Z3830⟩,⟨⟨Z971,(R (R Z5328 u20 20) u27 27),Z971,Z971⟩,⟨Z2041,(R Z6136 u99 99),Z2041,Z2041⟩,⟨(R Z2892 u104 104),Z7381,(R Z2892 u104 104),(R Z2892 u104 104)⟩,(R Z4273 u20 20)⟩,⟨⟨Z1184,(R Z5474 u106 106),Z1184,Z1184⟩,⟨(R u109 Z2324 109),Z6424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R Z7735 u99 99),Z3237,Z3237⟩,(R Z4507 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4564 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1195,(R Z5488 u106 106),Z1195,Z1195⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,(R Z7742 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z221 65),(R Z5105 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1483 29),(R (R Z5638 u26 26) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2557 113),(R Z6614 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5216 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1789,Z5871,Z1789,Z1789⟩,⟨Z2777,(R Z6868 u64 64),Z2777,Z2777⟩,Z3868⟩,⟨⟨Z985,(R (R (R Z5340 u20 20) u26 26) u27 27),Z985,Z985⟩,⟨(R (R Z2055 u8 8) u39 39),Z6156,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2942,(R Z7511 u64 64),Z2942,Z2942⟩,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4671 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1234,(R (R Z5516 u26 26) u112 112),Z1234,Z1234⟩,⟨(R u45 Z2395 45),Z6476,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R (R Z7772 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5129 u27 27) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1508 29),(R Z5679 u27 27),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5238 u26 26) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1832,(R Z6000 u104 104),Z1832,Z1832⟩,⟨Z2815,Z7017,Z2815,Z2815⟩,(R (R Z4128 u20 20) u78 78)⟩,⟨⟨(R Z1041 u92 92),(R Z5381 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2199,Z6216,Z2199,Z2199⟩,⟨(R u60 Z3004 60),Z7559,(R u60 Z3004 60),(R u60 Z3004 60)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4731,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z5555,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z7806 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5164 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1590 93),Z5785,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2678 u124 124),Z6752,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5278 u79 79) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1869 u99 99) u104 104),Z6038,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2840,(R Z7157 u64 64),Z2840,Z2840⟩,(R Z4184 u78 78)⟩,⟨⟨Z1119,(R Z5414 u20 20),Z1119,Z1119⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6278,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7629 u64 64),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5082 u20 20) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1401,(R (R Z5589 u26 26) u27 27),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z6584 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨Z455,(R (R Z5193 u20 20) u79 79),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6839 u99 99),Z2750,Z2750⟩,Z3793⟩,⟨⟨Z933,(R (R Z5306 u79 79) u112 112),Z933,Z933⟩,⟨(R Z1972 u104 104),Z6082,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2871,Z7275,Z2871,Z2871⟩,(R Z4239 u79 79)⟩,⟨⟨Z1155,(R Z5442 u26 26),Z1155,Z1155⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z7670,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4452 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4596 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,Z5495,Z1199,Z1199⟩,⟨(R u45 Z2335 45),(R Z6448 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u96 Z3294 96),(R Z7746 u104 104),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z244,(R (R Z5110 u78 78) u112 112),Z244,Z244⟩,⟨(R u93 Z1487 93),(R (R Z5643 u26 26) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5221 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1820,Z5962,Z1820,Z1820⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩,Z3876⟩,⟨⟨Z1018,(R (R (R Z5347 u20 20) u26 26) u112 112),Z1018,Z1018⟩,⟨(R u109 Z2122 109),Z6186,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),(R Z7530 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z4294 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1238 96),(R Z5522 u27 27),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6484,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3341,(R Z7782 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z317,(R (R Z5134 u27 27) u78 78),Z317,Z317⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5693 u27 27) u112 112),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u60 Z2645 60),Z6680,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3689⟩,⟨⟨(R Z695 u16 16),(R (R Z5243 u26 26) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1836,Z6008,Z1836,Z1836⟩,⟨Z2820,(R Z7099 u104 104),Z2820,Z2820⟩,(R (R Z4144 u27 27) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z5388 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2225,(R Z6230 u64 64),Z2225,Z2225⟩,⟨Z3041,(R Z7589 u104 104),Z3041,Z3041⟩,Z4345⟩⟩,⟨⟨⟨Z87,(R (R Z5059 u78 78) u79 79),Z87,Z87⟩,⟨(R u93 Z1293 93),(R Z5570 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R Z7810 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z5176 u78 78) u106 106),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5798 u106 106),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2682 49),Z6766,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3741⟩,⟨⟨(R Z906 u20 20),(R Z5283 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6052,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2846,(R Z7180 u104 104),Z2846,Z2846⟩,(R (R Z4192 u20 20) u79 79)⟩,⟨⟨Z1133,Z5422,Z1133,Z1133⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6292 u64 64),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7651 u64 64),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5087 u20 20) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1406,(R (R Z5610 u26 26) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2529 49),(R Z6592 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨(R u12 Z470 12),(R (R Z5198 u20 20) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1735,(R (R Z5845 u106 106) u112 112),Z1735,Z1735⟩,⟨Z2757,Z6843,Z2757,Z2757⟩,Z3810⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z5313 u20 20),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R Z1976 u104 104),Z6092,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2879,(R Z7323 u99 99),Z2879,Z2879⟩,(R Z4251 u79 79)⟩,⟨⟨Z1169,(R (R Z5449 u27 27) u112 112),Z1169,Z1169⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7674,Z3208,Z3208⟩,(R Z4468 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5501 u112 112),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2339 45),(R Z6460 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,Z7750,Z3317,Z3317⟩⟩,⟨⟨Z264,(R (R (R Z5115 u26 26) u27 27) u78 78),Z264,Z264⟩,⟨(R u93 Z1491 93),(R Z5649 u26 26),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5226 u79 79),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨Z2785,(R Z6993 u104 104),Z2785,Z2785⟩,Z3880⟩,⟨⟨Z1028,(R (R Z5354 u20 20) u27 27),Z1028,Z1028⟩,⟨Z2152,(R Z6200 u99 99),Z2152,Z2152⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7538 u64 64) u99 99),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4694 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1242 96),(R (R Z5527 u27 27) u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6492 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3357,(R Z7797 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5150 u78 78) u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1535 93),(R (R Z5698 u27 27) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2664,Z6692,Z2664,Z2664⟩,Z3706⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5251 u27 27) u79 79) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,Z6016,Z1858,Z1858⟩,⟨(R u103 Z2827 103),(R Z7128 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5401 u20 20) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2240 u99 99),Z6246,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3045,(R Z7598 u99 99),Z3045,Z3045⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5066 u78 78) u79 79) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,Z5575,Z1353,Z1353⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7825,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5181 u78 78),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z5806,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R u113 Z2720 113),Z6774,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩,⟨⟨Z922,(R (R Z5294 u79 79) u106 106),Z922,Z922⟩,⟨Z1934,Z6064,Z1934,Z1934⟩,⟨Z2853,Z7212,Z2853,Z2853⟩,(R (R Z4208 u27 27) u79 79)⟩,⟨⟨Z1142,Z5430,Z1142,Z1142⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z6362,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7658 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4430 u26 26)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5092 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1410 u92 92),(R Z5621 u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2549 113),(R (R Z6599 u64 64) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3527⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5204 u20 20) u79 79),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1751,(R Z5855 u112 112),Z1751,Z1751⟩,⟨Z2768,(R Z6850 u99 99),Z2768,Z2768⟩,Z3823⟩,⟨⟨Z967,(R (R Z5322 u20 20) u112 112),Z967,Z967⟩,⟨(R (R u103 Z2027 103) u104 104),Z6118,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2889 u104 104),(R Z7370 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩,(R Z4258 u20 20)⟩,⟨⟨Z1173,Z5464,Z1173,Z1173⟩,⟨(R u109 Z2321 109),(R Z6418 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),(R Z7684 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4493 u27 27) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4655 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),(R Z5511 u26 26),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u45 Z2383 45),Z6468,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,(R Z7762 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5122 u26 26) u78 78) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),(R Z5674 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),Z6654,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5231 u79 79),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨Z2802,(R Z7003 u99 99),Z2802,Z2802⟩,Z3885⟩,⟨⟨(R Z1037 u92 92),(R Z5373 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2162,Z6208,Z2162,Z2162⟩,⟨(R Z2997 u106 106),(R Z7542 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4318 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4707 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1246 72),(R Z5544 u106 106),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u49 Z2494 49),(R Z6540 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3375,(R Z7801 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5159 u78 78),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1569 29),(R Z5707 u27 27),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2673,(R Z6712 u64 64),Z2673,Z2673⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5256 u27 27) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6026 u64 64),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2831,(R (R Z7144 u64 64) u99 99),Z2831,Z2831⟩,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1108,(R (R Z5408 u20 20) u112 112),Z1108,Z1108⟩,⟨(R u60 Z2245 60),(R Z6260 u99 99),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R Z7608 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4369 u26 26)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5071 u78 78) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u92 92),(R Z5580 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2520 113),(R Z6576 u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3467,Z7846,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5186 u78 78) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5812,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2742,(R Z6809 u99 99),Z2742,Z2742⟩,Z3765⟩,⟨⟨Z926,(R Z5301 u79 79),Z926,Z926⟩,⟨Z1943,(R Z6072 u104 104),Z1943,Z1943⟩,⟨(R Z2864 u64 64),(R Z7262 u99 99),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4227 u79 79) u106 106)⟩,⟨⟨Z1146,(R Z5437 u26 26),Z1146,Z1146⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R Z7662 u104 104),Z3158,Z3158⟩,(R (R Z4444 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5098 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1473 29),(R (R (R Z5633 u26 26) u106 106) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2553 113),(R Z6606 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3542⟩,⟨⟨(R u12 Z517 12),(R (R Z5209 u26 26) u79 79),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1762 u106 106),Z5862,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2773,(R Z6856 u104 104),Z2773,Z2773⟩,Z3854⟩,⟨⟨Z979,(R Z5330 u20 20),Z979,Z979⟩,⟨Z2042,(R Z6140 u104 104),Z2042,Z2042⟩,⟨Z2893,(R Z7382 u64 64),Z2893,Z2893⟩,(R Z4274 u20 20)⟩,⟨⟨Z1186,(R Z5476 u112 112),Z1186,Z1186⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,(R Z7736 u99 99),Z3242,Z3242⟩,(R Z4508 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,(R (R Z5489 u106 106) u112 112),Z1196,Z1196⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R Z7743 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z226 65),(R Z5106 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1484 93),(R Z5639 u26 26),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2558 113),(R Z6616 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3559⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5217 u79 79) u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1791 u39 39),Z5954,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2778,(R Z6873 u64 64),Z2778,Z2778⟩,Z3873⟩,⟨⟨Z986,(R (R Z5342 u20 20) u26 26),Z986,Z986⟩,⟨(R u45 Z2084 45),(R Z6168 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z7522 u99 99),Z2946,Z2946⟩,(R (R Z4286 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4672 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u72 Z1235 72) 96),(R Z5517 u26 26),(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨(R u45 Z2398 45),Z6478,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5131 u27 27) u78 78) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1509 29),(R (R (R Z5688 u27 27) u106 106) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5240 u26 26) u79 79) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R u103 Z2816 103),Z7029,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1042,(R (R Z5383 u20 20) u106 106),Z1042,Z1042⟩,⟨Z2209,Z6218,Z2209,Z2209⟩,⟨(R u60 Z3005 60),(R Z7570 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5557,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2509 113),Z6550,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R (R Z7807 u64 64) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z5172 u78 78) u106 106),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1592 93),Z5788,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2679 u124 124),(R Z6756 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5279 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1870 u104 104),Z6046,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2841,Z7165,Z2841,Z2841⟩,(R Z4187 u78 78)⟩,⟨⟨Z1120,(R Z5417 u20 20),Z1120,Z1120⟩,⟨(R u60 Z2254 60),Z6280,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7643 u99 99),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1402,(R (R (R Z5593 u26 26) u27 27) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2525 49),(R Z6586 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩,⟨⟨Z459,(R (R Z5194 u20 20) u79 79),Z459,Z459⟩,⟨Z1712,(R Z5841 u106 106),Z1712,Z1712⟩,⟨Z2751,(R Z6840 u104 104),Z2751,Z2751⟩,Z3794⟩,⟨⟨Z934,(R Z5308 u79 79),Z934,Z934⟩,⟨(R Z1973 u104 104),Z6084,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2873,(R Z7277 u64 64),Z2873,Z2873⟩,(R Z4240 u79 79)⟩,⟨⟨Z1158,(R Z5445 u27 27),Z1158,Z1158⟩,⟨(R u109 Z2313 109),(R Z6398 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7671,Z3195,Z3195⟩,(R Z4462 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,Z5497,Z1200,Z1200⟩,⟨(R u45 Z2336 45),Z6454,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u96 Z3299 96),(R (R Z7747 u64 64) u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z247,(R Z5111 u78 78),Z247,Z247⟩,⟨(R u93 Z1488 93),(R (R Z5645 u26 26) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨(R u12 Z567 12),(R (R Z5222 u26 26) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1821,Z5964,Z1821,Z1821⟩,⟨Z2782,(R Z6958 u64 64),Z2782,Z2782⟩,Z3877⟩,⟨⟨Z1019,(R (R Z5350 u20 20) u26 26),Z1019,Z1019⟩,⟨(R u109 Z2128 109),Z6194,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2958 60),(R (R Z7531 u99 99) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4296 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4687,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1239 72),(R Z5523 u27 27),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2456 u64 64),Z6486,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3351,(R Z7783 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5136 u27 27) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5694 u27 27),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R Z2651 u20 20),Z6682,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3690⟩,⟨⟨Z696,(R (R Z5245 u26 26) u79 79),Z696,Z696⟩,⟨Z1837,Z6010,Z1837,Z1837⟩,⟨(R u103 Z2821 103),(R Z7106 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4152 u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z5389 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2236 u99 99),(R Z6232 u64 64),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3042,Z7590,Z3042,Z3042⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5060 u26 26) u78 78) u79 79),Z88,Z88⟩,⟨(R u93 Z1299 93),(R Z5571 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,(R (R Z7811 u64 64) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5177 u78 78) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5800 u106 106),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2708 113),Z6767,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5284 u79 79),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6054,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2847,Z7183,Z2847,Z2847⟩,(R Z4196 u79 79)⟩,⟨⟨Z1134,Z5425,Z1134,Z1134⟩,⟨(R u12 Z2260 12),Z6350,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7652 u99 99) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,Z4417⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5088 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1407 u92 92),(R Z5616 u26 26),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2530 49),(R Z6594 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5201 u20 20) u79 79) u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1736,(R (R Z5846 u106 106) u112 112),Z1736,Z1736⟩,⟨Z2762,(R Z6847 u64 64),Z2762,Z2762⟩,Z3813⟩,⟨⟨(R Z959 u20 20),(R (R Z5314 u20 20) u26 26),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6094,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2881,(R Z7334 u99 99),Z2881,Z2881⟩,(R Z4252 u79 79)⟩,⟨⟨Z1170,(R Z5450 u27 27),Z1170,Z1170⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7678,Z3209,Z3209⟩,(R Z4476 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5502 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2363 109),(R Z6462 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7753 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z265,(R (R Z5118 u26 26) u78 78),Z265,Z265⟩,⟨(R u93 Z1492 93),(R Z5652 u26 26),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5228 u79 79) u106 106),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1825,Z5982,Z1825,Z1825⟩,⟨Z2786,Z6994,Z2786,Z2786⟩,Z3881⟩,⟨⟨Z1031,(R (R Z5357 u20 20) u27 27),Z1031,Z1031⟩,⟨Z2156,(R Z6202 u104 104),Z2156,Z2156⟩,⟨(R Z2994 u124 124),(R Z7539 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4696 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1243 72),(R Z5528 u27 27),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6534 u99 99),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3359,(R Z7798 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5152 u78 78) u112 112),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1553,(R (R Z5700 u27 27) u112 112),Z1553,Z1553⟩,⟨Z2666,Z6696,Z2666,Z2666⟩,Z3707⟩,⟨⟨(R Z748 u16 16),(R (R Z5252 u27 27) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,Z6018,Z1859,Z1859⟩,⟨Z2828,(R Z7136 u64 64),Z2828,Z2828⟩,(R Z4165 u78 78)⟩,⟨⟨Z1091,(R (R Z5403 u20 20) u112 112),Z1091,Z1091⟩,⟨(R Z2241 u99 99),Z6248,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3046 u124 124),(R Z7599 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5067 u78 78) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u92 92),Z5576,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z6570 u99 99) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,Z7833,Z3462,Z3462⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5182 u78 78),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1659,(R Z5807 u112 112),Z1659,Z1659⟩,⟨Z2731,Z6775,Z2731,Z2731⟩,Z3761⟩,⟨⟨Z923,(R (R Z5296 u79 79) u106 106),Z923,Z923⟩,⟨Z1936,(R Z6066 u99 99),Z1936,Z1936⟩,⟨Z2856,Z7231,Z2856,Z2856⟩,(R Z4216 u79 79)⟩,⟨⟨Z1143,(R Z5433 u26 26),Z1143,Z1143⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6366 u99 99),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7659 u64 64) u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4433 u26 26)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5093 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1411 u92 92),(R Z5623 u26 26),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z6600 u64 64) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5206 u20 20) u79 79),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1759 u106 106),(R Z5856 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2769,(R Z6851 u99 99),Z2769,Z2769⟩,Z3825⟩,⟨⟨Z969,(R Z5323 u20 20),Z969,Z969⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6132,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2890 u104 104),Z7378,(R Z2890 u104 104),(R Z2890 u104 104)⟩,(R Z4260 u20 20)⟩,⟨⟨Z1174,(R Z5466 u106 106),Z1174,Z1174⟩,⟨(R u109 Z2322 109),(R Z6420 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z7733 u99 99) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4495 u27 27) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4656 u106 106) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1230 72),(R Z5512 u26 26),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z2385 45),Z6470,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,(R (R Z7769 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5123 u26 26) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1496 93),(R (R Z5675 u27 27) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5233 u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1829,(R Z5994 u99 99),Z1829,Z1829⟩,⟨Z2805,(R (R Z7008 u64 64) u99 99),Z2805,Z2805⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1038,(R (R Z5375 u20 20) u106 106),Z1038,Z1038⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7543 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,(R Z4319 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4708 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u72 Z1247 72) 96),Z5547,(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨(R u49 Z2505 49),Z6542,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R (R Z7802 u64 64) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z5160 u78 78) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5757,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R Z2675 u124 124),Z6721,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5257 u27 27) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6028 u64 64),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7145 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1111,(R (R Z5410 u20 20) u112 112),Z1111,Z1111⟩,⟨(R u12 Z2246 12),Z6272,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3050 u124 124),(R (R Z7611 u64 64) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4373 u27 27)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5072 u78 78) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,Z5582,Z1358,Z1358⟩,⟨(R u113 Z2521 113),(R Z6578 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,(R Z7848 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z434 65),(R Z5188 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5813,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2743,(R Z6820 u99 99),Z2743,Z2743⟩,Z3767⟩,⟨⟨Z927,(R Z5302 u79 79),Z927,Z927⟩,⟨Z1945,Z6074,Z1945,Z1945⟩,⟨Z2867,(R Z7265 u104 104),Z2867,Z2867⟩,(R (R Z4228 u79 79) u106 106)⟩,⟨⟨Z1147,(R (R Z5438 u26 26) u112 112),Z1147,Z1147⟩,⟨(R u45 Z2298 45),Z6380,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),(R Z7663 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4445 u26 26)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5101 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1474 29),(R (R Z5634 u26 26) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2554 113),(R Z6608 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3543⟩,⟨⟨(R u12 Z519 12),(R (R Z5210 u27 27) u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1763 u106 106),(R Z5864 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2774,(R Z6857 u104 104),Z2774,Z2774⟩,Z3860⟩,⟨⟨Z980,(R (R Z5335 u20 20) u112 112),Z980,Z980⟩,⟨Z2044,Z6148,Z2044,Z2044⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4276 u20 20)⟩,⟨⟨Z1187,Z5477,Z1187,Z1187⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3243,(R Z7737 u99 99),Z3243,Z3243⟩,(R Z4512 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,(R Z5493 u106 106),Z1197,Z1197⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,(R Z7744 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5108 u78 78) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),(R Z5641 u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2575,(R Z6620 u104 104),Z2575,Z2575⟩,Z3561⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5218 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨Z2779,Z6876,Z2779,Z2779⟩,Z3874⟩,⟨⟨Z988,(R (R Z5343 u20 20) u26 26),Z988,Z988⟩,⟨Z2107,Z6172,Z2107,Z2107⟩,⟨(R u60 Z2947 60),(R Z7523 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4288 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4675 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1236 96),(R Z5519 u26 26),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6480,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,(R Z7776 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z300,(R (R Z5132 u27 27) u78 78),Z300,Z300⟩,⟨(R u29 Z1510 29),(R (R Z5691 u27 27) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2626 u99 99),(R Z6672 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3656⟩,⟨⟨(R Z693 u16 16),(R (R Z5241 u26 26) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1834,Z6004,Z1834,Z1834⟩,⟨Z2817,(R Z7030 u64 64),Z2817,Z2817⟩,(R Z4136 u78 78)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5385 u20 20) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2211,Z6220,Z2211,Z2211⟩,⟨Z3037,(R Z7577 u64 64),Z3037,Z3037⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5558,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2510 113),Z6552,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z7808 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5173 u78 78) u106 106) u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1594 93),(R Z5796 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2680 u124 124),Z6759,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3737⟩,⟨⟨Z883,(R (R Z5280 u79 79) u112 112),Z883,Z883⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6048,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2843,(R Z7169 u64 64),Z2843,Z2843⟩,(R Z4188 u78 78)⟩,⟨⟨Z1127,(R Z5418 u26 26),Z1127,Z1127⟩,⟨(R u12 Z2255 12),Z6284,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7644 u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5084 u20 20) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1403,(R (R Z5597 u26 26) u27 27),Z1403,Z1403⟩,⟨(R u49 Z2526 49),(R Z6588 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R u12 Z460 12),(R (R (R Z5195 u20 20) u26 26) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1723,(R Z5842 u106 106),Z1723,Z1723⟩,⟨Z2752,Z6841,Z2752,Z2752⟩,Z3799⟩,⟨⟨Z936,(R Z5309 u79 79),Z936,Z936⟩,⟨(R Z1974 u104 104),Z6086,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2875,Z7285,Z2875,Z2875⟩,(R Z4247 u79 79)⟩,⟨⟨Z1164,(R (R Z5447 u27 27) u106 106),Z1164,Z1164⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R Z7672 u64 64),Z3206,Z3206⟩,(R Z4463 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4602 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z5498,Z1201,Z1201⟩,⟨(R u45 Z2337 45),Z6456,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u96 Z3305 96),Z7748,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z255,(R Z5113 u78 78),Z255,Z255⟩,⟨(R u93 Z1489 93),(R (R Z5646 u26 26) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2586 49),Z6632,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5223 u27 27) u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨Z2783,(R Z6981 u64 64),Z2783,Z2783⟩,Z3878⟩,⟨⟨Z1022,(R (R Z5351 u20 20) u26 26),Z1022,Z1022⟩,⟨Z2150,Z6196,Z2150,Z2150⟩,⟨Z2979,(R Z7532 u99 99),Z2979,Z2979⟩,(R Z4298 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1240,(R (R Z5525 u27 27) u106 106),Z1240,Z1240⟩,⟨(R Z2457 u16 16),Z6488,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,(R (R Z7786 u64 64) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5137 u27 27) u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),(R Z5696 u27 27),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2660,Z6684,Z2660,Z2660⟩,Z3691⟩,⟨⟨(R Z745 u16 16),(R (R Z5246 u26 26) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1838,Z6012,Z1838,Z1838⟩,⟨Z2822,(R Z7110 u104 104),Z2822,Z2822⟩,(R Z4156 u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5398 u20 20) u106 106) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2237 u99 99),Z6242,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3043,(R Z7596 u64 64),Z3043,Z3043⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5061 u27 27) u78 78) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,(R Z5572 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R (R Z7814 u64 64) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z5178 u78 78) u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5801 u106 106),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2714 113),(R Z6770 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨Z920,(R (R Z5292 u79 79) u106 106),Z920,Z920⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨Z2850,Z7184,Z2850,Z2850⟩,(R Z4200 u79 79)⟩,⟨⟨Z1139,(R Z5426 u112 112),Z1139,Z1139⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6354,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7653 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4420⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5089 u26 26) u78 78),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1408 u92 92),(R Z5619 u26 26),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2531 49),(R Z6596 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3506⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5202 u20 20) u79 79),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1737,(R Z5849 u106 106),Z1737,Z1737⟩,⟨Z2763,(R (R Z6848 u99 99) u104 104),Z2763,Z2763⟩,Z3816⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5317 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6096,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2884,Z7336,Z2884,Z2884⟩,(R Z4254 u20 20)⟩,⟨⟨Z1171,(R Z5452 u27 27),Z1171,Z1171⟩,⟨(R u109 Z2319 109),(R Z6414 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7680,Z3211,Z3211⟩,(R Z4477 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z5505,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),(R Z6464 u104 104),(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,⟨Z3319,(R Z7758 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z267,(R (R (R Z5120 u26 26) u78 78) u106 106),Z267,Z267⟩,⟨(R u93 Z1493 93),(R Z5671 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),(R Z6650 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩,⟨⟨(R u12 Z580 12),(R Z5229 u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1826,Z5984,Z1826,Z1826⟩,⟨Z2787,(R Z7000 u64 64),Z2787,Z2787⟩,Z3882⟩,⟨⟨Z1034,(R (R (R Z5358 u20 20) u27 27) u112 112),Z1034,Z1034⟩,⟨Z2158,(R Z6204 u104 104),Z2158,Z2158⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7540 u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4703 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u72 Z1244 72) 96),(R Z5530 u27 27),(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6536 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3372,(R Z7799 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u72 Z332 72),(R Z5156 u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1567 29),(R (R Z5701 u27 27) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2667,Z6704,Z2667,Z2667⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5253 u27 27) u79 79) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u103 Z2829 103),(R Z7138 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4167 u78 78)⟩,⟨⟨Z1095,(R Z5406 u20 20),Z1095,Z1095⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R Z3047 u124 124),(R (R Z7604 u64 64) u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1355 u92 92),(R Z5577 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7835,Z3463,Z3463⟩⟩,⟨⟨Z406,(R (R Z5183 u78 78) u112 112),Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5809 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R Z6797 u99 99),Z2734,Z2734⟩,Z3762⟩,⟨⟨Z924,(R (R Z5297 u79 79) u106 106),Z924,Z924⟩,⟨Z1937,(R Z6068 u99 99),Z1937,Z1937⟩,⟨Z2859,Z7254,Z2859,Z2859⟩,(R Z4219 u79 79)⟩,⟨⟨Z1144,(R Z5434 u26 26),Z1144,Z1144⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6368 u99 99),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7660 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4436 u26 26)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5096 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1468 29),(R Z5624 u26 26),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2551 113),(R Z6602 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3536⟩,⟨⟨Z512,(R (R Z5207 u20 20) u79 79),Z512,Z512⟩,⟨(R Z1760 u106 106),Z5858,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2770,(R Z6852 u99 99),Z2770,Z2770⟩,Z3829⟩,⟨⟨Z970,(R Z5326 u20 20),Z970,Z970⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6134 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2891 u104 104),Z7379,(R Z2891 u104 104),(R Z2891 u104 104)⟩,(R (R Z4262 u20 20) u26 26)⟩,⟨⟨Z1181,Z5469,Z1181,Z1181⟩,⟨(R u109 Z2323 109),Z6422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z7734 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4496 u27 27) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4660 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1232 96),(R (R Z5514 u26 26) u106 106),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u45 Z2386 45),Z6472,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,(R (R Z7770 u99 99) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5125 u26 26) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1497 93),(R Z5676 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2605 113),Z6658,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5234 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1830,(R Z5996 u99 99),Z1830,Z1830⟩,⟨Z2809,(R Z7009 u104 104),Z2809,Z2809⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R Z1039 u92 92),(R (R Z5377 u20 20) u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2197,Z6212,Z2197,Z2197⟩,⟨Z2999,(R Z7544 u104 104),Z2999,Z2999⟩,(R Z4321 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R Z5552 u106 106),Z1254,Z1254⟩,⟨(R u113 Z2506 113),Z6544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,(R Z7803 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u103 Z345 103),(R Z5161 u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5769 u106 106) u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R Z2676 u124 124),(R Z6722 u99 99),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5273 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6034,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7148 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4176 u78 78)⟩,⟨⟨Z1114,(R (R Z5411 u20 20) u112 112),Z1114,Z1114⟩,⟨(R u60 Z2248 60),Z6274,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3051,(R Z7617 u64 64),Z3051,Z3051⟩,Z4381⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1359 u92 92),Z5583,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2522,(R Z6580 u99 99),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u65 Z441 65),(R Z5189 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2748,(R Z6821 u104 104),Z2748,Z2748⟩,Z3771⟩,⟨⟨Z928,(R (R Z5303 u79 79) u112 112),Z928,Z928⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨Z2868,(R Z7269 u104 104),Z2868,Z2868⟩,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z1148,(R Z5439 u26 26),Z1148,Z1148⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3180 u64 64),(R (R Z7666 u64 64) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4450 u26 26) u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5102 u26 26) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5636 u26 26) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2555 113),(R Z6610 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨Z554,(R Z5213 u79 79),Z554,Z554⟩,⟨(R Z1787 u39 39),(R Z5865 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2775,(R (R Z6862 u64 64) u104 104),Z2775,Z2775⟩,Z3861⟩,⟨⟨Z983,(R Z5338 u20 20),Z983,Z983⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,⟨(R u113 Z2921 113),(R Z7493 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4277 u20 20)⟩,⟨⟨Z1190,Z5479,Z1190,Z1190⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3245,(R (R Z7740 u64 64) u99 99),Z3245,Z3245⟩,Z4553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26769 ok26769)
