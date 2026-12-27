import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s33087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 9076843016143592292400) (lf 57349)) (node (lf 3154485291) (lf 1135023665269669972) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 138550143057966) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 114362363183131) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3375473) (lf 9076897092324469669996) (lf 13624500363)) (node (lf 16174686383) (lf 12214255632) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 12214845494) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 7305703363693911605260) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 10470015004) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 16912449614) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 8560262105793049591822) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579351) (lf 954870335466537012) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702576) (lf 819749698637578284) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 936845490522554404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3457357) (lf 9002983986652628320312) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 16912769148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249052438445024641036) (lf 900818889976905780) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257831) (lf 1130534361642156102) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 1135023662652096528) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 14227767360) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856897071) (lf 1062963870664851468) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47832446984211) (lf 918823944785068062) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 100066161770526) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 131956428636256) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980596) (lf 7969786154746709934100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 112155286855744) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 954857687458938924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1130500274499485732) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 1098992669294493732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 9076843027138708570180) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 783713199668314128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 138550545711156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 89620801110032) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 7822203199355556839452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385))) (node (node (lf 5972877333) (lf 810742501865848876) (lf 5972877333) (lf 5972877333)) (node (lf 8389140541) (lf 954849990877544478) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 114359612309516) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 1107999867475509268) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 7379517380278345973806) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1062963872409681958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 1071975472529522776) (lf 10134610055)) (node (lf 1450033) (lf 11543085072) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 954863182198456374) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930667) (lf 936830095748923404) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 131952334995472) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 963882478899740748) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177905) (lf 7969822180245194080270) (lf 16175177905) (lf 16175177905))) (node (node (lf 10478164998020038606868) (lf 900815593925050414) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 783720901618548780) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 1130522263255973902) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 7969822184643240591382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427527) (lf 116561319460942) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130531061630828592) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 936857585955946544) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 9002893914660080746552) (lf 548883)) (node (lf 15772000427) (lf 14362001475) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 7896026217641687826484) (lf 15638143177) (lf 15638143177)) (node (lf 7986815079) (lf 972885279906660420) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740152582155) (lf 3178869) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 116553870213136) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 112155421147200) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104127590573) (lf 8707655913298387664908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 774706001621647390) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 963886876946251860) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 9076861011850404134926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 12080021539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1008900880973955116) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 1130500273559961622) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 8781442902787499622436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3440975) (lf 9076861034940148318264) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1032259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 918833288486420532) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 138003206504536) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3473789) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568007182266614972436) (lf 16107044880) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007239381) (lf 15033172032) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438324303) (lf 9076842996352382992396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118208171532435) (lf 954849988058832926) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 954849988058808350) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 16107159664) (lf 761883) (lf 761883)) (node (lf 1135041811574325428) (lf 936849887495389204) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351717) (lf 117653516083264) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 131952938975276) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 1130512369127571492) (lf 15101272273) (lf 15101272273)) (node (lf 3391773) (lf 7305703377987562766374) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 1062963874557165638) (lf 13221798021)) (node (lf 96218744414351) (lf 86866653331472) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 954863182198341686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 1130537662727225452) (lf 15638241481) (lf 15638241481))) (node (node (lf 86871016292486) (lf 95662008287248) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 7527082315773431414812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 131954818023496) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 7969669057857863204878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261056277933637652) (lf 918828892922937388) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094009373) (lf 131951999451166) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1130531059214909452) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 936838892513165334) (lf 1040507) (lf 1040507))) (node (node (lf 10846928735012479320070) (lf 954875276826345539) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 819750798149206062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 1130522264866586662) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8781623047872106397734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 1071984268622545000) (lf 13355901063)) (node (lf 35737416622097) (lf 819750793317302288) (lf 35737416622097) (lf 35737416622097)) (node (lf 131956429430988) (lf 1135007169977630774) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792429645) (lf 6493929530858903093260) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 1597456) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 918820094346887196) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 13691240524) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 936856484162600974) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684861589) (lf 1080959579020197934) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1130537656418992142) (lf 15101304989) (lf 15101304989)) (node (lf 16913400032) (lf 936857584211116054) (lf 16913400032) (lf 16913400032))) (node (node (lf 15637733541) (lf 639011) (lf 15637733541) (lf 15637733541)) (node (lf 1477229061188665412) (lf 112161863598126) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7852564549) (lf 1130538758212337712) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 8781541988576371720240) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 9076689898154307928120) (lf 1204357)) (node (lf 8633859947400709554314) (lf 15033983072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 819754096684089396) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 138546787123216) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 112158642372672) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368016167084) (lf 8707691942095406694412) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087049461892) (lf 1134992876326379548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007677) (lf 783713200876404766) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565960) (lf 138552693194836) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724936101521842143284) (lf 6494001592850987663380) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15033680028) (lf 1135006073083625524) (lf 15033680028) (lf 15033680028)) (node (lf 1614019) (lf 94566456229932) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 138002669158422) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 8707691955289546227748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 7969885260326791331908) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 138551552360572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 1135006070466002996) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 138005085552756) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 86871887822876) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 16912449600) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192090799) (lf 6493920524759159963662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 1130485979237498892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162423) (lf 9076680871163843870740) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773348927598900822020) (lf 548928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 7379508373079091216430) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 138002669273124) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 936849888703348774) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 8781623065464292442182) (lf 4764852231)) (node (lf 131404458746023) (lf 783720896249823248) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 7527172402059630149686) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 112163272884240) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 7379517370382741323804) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 13422805064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194349) (lf 936839991487938574) (lf 16175194349) (lf 16175194349))) (node (node (lf 253979) (lf 1080958479508570156) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 6641611587432091074604) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1130485979371716622) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 6789194535126662774806) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 13691543628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 1008901980485582894) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 7969822198936891752496) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13422870660) (lf 3342697) (lf 1099008065410072684) (lf 13422870660)) (node (lf 62126769446957) (lf 1008901980485435408) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8855401025763917086774) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873101) (lf 6789140486433576091660) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1135023662652096590) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 936857583674245134) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 1135002774548742190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 98967589650476) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1130494775867523092) (lf 16980353229) (lf 16980353229)) (node (lf 16913400032) (lf 1107999867609726998) (lf 16913400032) (lf 16913400032))) (node (node (lf 1450149) (lf 138549404860494) (lf 1450149) (lf 1450149)) (node (lf 119311039013063) (lf 95665967972398) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443580645) (lf 1130522266074546232) (lf 16443580645) (lf 16443580645)) (node (lf 3178809) (lf 1071971072335527984) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1071971072872398904) (lf 1204359)) (node (lf 59926672416805) (lf 16107044931) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 12080119860) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 972886377069330459) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3342711) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 131948912164880) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 639040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007367613317292) (lf 936857583540027404) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838659603) (lf 774708756708950046) (lf 5838659603) (lf 5838659603)) (node (lf 1007679) (lf 98966650126366) (lf 1007679) (lf 1007679)) (node (lf 123709622493385) (lf 131955757547606) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461525) (lf 9002758786880050085908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 963864884029276204) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 1130537656955863062) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457297) (lf 972891879727890468) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1220741) (lf 3490135) (lf 1062963874422947908) (lf 1220741)) (node (lf 61026184060967) (lf 10469212176) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 117659824472116) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621353597059760200) (lf 1130534362850115672) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 94568469331996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1080973869248528456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 7969660050658608447502) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870386419851410) (lf 89620801896478) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 963857187447881758) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 828739301008433164) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 972891878654148628) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369347237) (lf 8456265792) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 8855247898978539700270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130534359360454692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 936857585284857894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1171591) (lf 3539297) (lf 9076843028238220197958) (lf 1171591)) (node (lf 8781442908838841073806) (lf 918828887084204048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879339945998) (lf 9298059833138968330294) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943787) (lf 5534689831825006821388) (lf 16040943787) (lf 16040943787))) (node (node (lf 149536802742286) (lf 116561319460880) (lf 149536802742286) (lf 149536802742286)) (node (lf 93696104730989123407855638) (lf 954848888547180572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 116561923440716) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 936845489046159374) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 7822203208151649861676) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1130504671069667342) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 8781442895090918227990) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282290311) (lf 112158642372675) (lf 12282290311) (lf 12282290311)) (node (lf 1035937878814244998) (lf 95665967857710) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7305793455477668479024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476770955) (lf 3211631) (lf 9076843038133824847960) (lf 11476770955)) (node (lf 11216124826914795126800) (lf 98961281417232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16309215443) (lf 123157516910646) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 6494001588452941152268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 85766403784732) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 117656200593486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1062963870799069198) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 918833285130780707) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015575691422) (lf 7822239236948668891180) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338127) (lf 1130512368053829652) (lf 6510338127) (lf 6510338127)) (node (lf 3227907) (lf 936839992964333604) (lf 3227907) (lf 3227907))) (node (node (lf 1908913) (lf 1080980471888609364) (lf 1908913) (lf 1908913)) (node (lf 15638012103) (lf 117659421818926) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 8707836077074692112432) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 9003074054247129382960) (lf 548869)) (node (lf 3020251147) (lf 1135023667417153620) (lf 3020251147) (lf 3020251147)) (node (lf 15638012101) (lf 11677974574) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041038983332) (lf 114362363895876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686381) (lf 1135007169977434128) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 1135007170112225334) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091565) (lf 936845488911941644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283283) (lf 954848888547205148) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271937331252) (lf 1134992876461064220) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348821) (lf 1032270) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 8781623034677966864398) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 1008905283517022260) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047669808) (lf 918828887084367916) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3490125) (lf 9076770962947600744504) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 16912449603) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 7822338320538517733428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577847527) (lf 1130537660177088582) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 116556688949264) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 116556688949312) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826572574799) (lf 1071971069919608844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 918841536971112478) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 819742002056183838) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 138553498501216) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 8560081965106489327636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1368227) (lf 10939383872) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 117659287601196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 1130504672546062372) (lf 15101321425) (lf 15101321425)) (node (lf 3408153) (lf 1107999868549251108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 9076861041537218084932) (lf 13221601413)) (node (lf 97318524510351) (lf 810734797835190288) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 12080627764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257865) (lf 1130537662458789992) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 94568939094032) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 9298122893429356281928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946281) (lf 6493929531958414721038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155863) (lf 819749701120606252) (lf 5973155863) (lf 5973155863)) (node (lf 4094074925) (lf 8855401012569777553438) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 138002669076492) (lf 2056403) (lf 2056403)) (node (lf 135805122822326) (lf 9076843000750429503508) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 125906229502117) (lf 109962102554696) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655336967) (lf 7896026214343152943150) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1071971071664439334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1098997070293794904) (lf 11208351879)) (node (lf 35737416622125) (lf 1135001672419213328) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353741) (lf 963870381587415094) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727060930637) (lf 7969660049559096819724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 131948912074768) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 7896125283639350624284) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 123158993305676) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 8560117990604973473806) (lf 16175145169) (lf 16175145169))) (node (node (lf 10478164998020038606860) (lf 95668451000366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1130531059349127182) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 9076626829067826954262) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322024707295297670) (lf 117653516173379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130533260654116912) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 9076680890955053170744) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 14362894422) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 8855256909476329340980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 1130522266879852612) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582149) (lf 3195253) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 123151745286160) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 954875276826345536) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307497500845) (lf 9002803818478277361676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733704834072708) (lf 10469531676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499763) (lf 7895981169550786134046) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 123159530176596) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781667380) (lf 6493929535256949604372) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15100797085) (lf 12080930868) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 1080958476085624876) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 1130504671606538262) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 9002803831672416895012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 9076870042139403075640) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1597566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 963869282075787316) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 138004280246376) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 16912449552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 123153758814272) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438291535) (lf 9076861010750892507148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782145171) (lf 1080953531370700830) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 10603724830) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 1135039055949430896) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 9002839851673342902292) (lf 2023543) (lf 2023543))) (node (node (lf 10773132750418740527108) (lf 123156241842240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 138550008840236) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 114360215437339) (lf 15101272273) (lf 15101272273)) (node (lf 3440925) (lf 936845490656772134) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1071971073811923014) (lf 1105927)) (node (lf 131403384971431) (lf 963857187447488528) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 1008906378532094006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145161) (lf 1108015258624950299) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667109314694) (lf 100060054863888) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 98966515908636) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 9298239987019668127816) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171696) (lf 8781325797102559870990) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 153937533927446) (lf 954857689941966892) (lf 153937533927446) (lf 153937533927446)) (node (lf 8389107757) (lf 138549069316126) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 9076536757075279380502) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912193109418018) (lf 954875284275494988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 918829986595995694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9076861025044543668262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 1099005866386817128) (lf 13356032135)) (node (lf 62126769446959) (lf 95661806960656) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430984) (lf 100064014483510) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792233005) (lf 6789077436038792790028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 138549404860432) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 963856087936253980) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 963886874261880910) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 7969876223440722624526) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 11678277678) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 7896017206044386557996) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1130538755930636302) (lf 14832804045) (lf 14832804045)) (node (lf 2064624) (lf 972891878788366358) (lf 2064624) (lf 2064624))) (node (node (lf 1450151) (lf 1335374) (lf 1450151) (lf 1450151)) (node (lf 114912455614661) (lf 963865983540903982) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 1130511270958104632) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 972891880533196848) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 972891881070067768) (lf 1335429)) (node (lf 1417261) (lf 123156242088032) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 918833285130879028) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 3162487) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 8456241168) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 116553870327872) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855504637150434525356) (lf 9076626823570268815372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248516) (lf 89620667678748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516147) (lf 7895990176750040891422) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 14228111444) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 7231871355800711905300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1835166) (lf 98966986276916) (lf 1835166) (lf 1835166)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1130522263792844822) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 936856485638996004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 9076689904751377694788) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 810733698323546128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 116560312827956) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040712) (lf 138005219770486) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25839664226311) (lf 3408255) (lf 25839664226311) (lf 25839664226311)) (node (lf 103916265447573) (lf 6420241642551826022428) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1032256) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058031) (lf 6789068429939049660430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 936857584076898324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 1597504) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 7527082325669036064814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 1130522264732368932) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 7969822193439333613606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 9002983994349209714758) (lf 2617434119)) (node (lf 131403384938639) (lf 810742494416699408) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339946054) (lf 900819986267308086) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040960235) (lf 5534662810227242549260) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005488064806924) (lf 10939383824) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 30239992635415) (lf 7896026204447548293148) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 963882476215320652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194345) (lf 7969741115451901263886) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286299) (lf 11543085091) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 783720897457799212) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1130493675953225742) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 936845489583030294) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282355879) (lf 13690830915) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 1080959575597252654) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 8560118009296671146032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3178861) (lf 1108015264664830060) (lf 1138699)) (node (lf 62125695672337) (lf 1080959575597105168) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 117659958689846) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 936838891842076684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3557007381) (lf 783715955829489692) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 9298113862040845713436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 116556688949326) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 8781541969884674048014) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 95668451393582) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1130500273425743892) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 9076843001849941131286) (lf 3162371) (lf 3162371))) (node (node (lf 1515685) (lf 10939777102) (lf 1515685) (lf 1515685)) (node (lf 14027399367) (lf 8855392014166615818286) (lf 14027399367) (lf 14027399367)) (node (lf 15638241477) (lf 1130531062167699512) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 1098992670099800112) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1098992670636671032) (lf 1335431)) (node (lf 59926672416781) (lf 16107724912) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 7896107282434980642868) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 1130522267014070342) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 638992) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 138546787237952) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 783715955963707422) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 810734802801426462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905638600) (lf 1080981566769725526) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461493) (lf 6789194534027151147028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 11543363628) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818520) (lf 1130538756467507222) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490065) (lf 1044949473765949476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1351813) (lf 3211609) (lf 1098992671441977412) (lf 1351813)) (node (lf 61026184060943) (lf 1134992876326060048) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 963869284760207412) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551800392) (lf 1130537661385048152) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 774704906270769180) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 13422411848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 131957436268718) (lf 8559955861018387841038) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 963870385950048390) (lf 86869874860062) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 10603839518) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 828739305504964620) (lf 1827027) (lf 1827027)) (node (lf 135805928259798) (lf 1044949472692207636) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12148056197) (lf 109962102161480) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130537657895387172) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7969885243834116915238) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3162467) (lf 9076861042636729712710) (lf 1237127)) (node (lf 8781505959783715651726) (lf 94563234840592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339913230) (lf 900819989488533558) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 6493920523659648335884) (lf 15772246187) (lf 15772246187))) (node (node (lf 149536802742284) (lf 117653516083216) (lf 149536802742284) (lf 149536802742284)) (node (lf 93696104730988573316399126) (lf 10469507100) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 954875279644983372) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177961) (lf 7969786151448175050766) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 1135011022027194524) (lf 8264925065921484406828) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241820701) (lf 1130511268139532302) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 9076590800270807924758) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503646887) (lf 112163273293900) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 900815588220796974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1130512369932877872) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 936856486444302384) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624254603) (lf 3244399) (lf 9076861052532334362712) (lf 13624254603)) (node (lf 11216124835161333678096) (lf 954862082686615568) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 1008906380545622070) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 6789149493632830849036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 918823944650850332) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 963856090620674076) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 15033172046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1071971070053826574) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399822) (lf 918833285130903604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 7896026213243641315372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 1130522263658627092) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 6789194542823244169252) (lf 3293443) (lf 3293443))) (node (node (lf 1908921) (lf 14228414548) (lf 1908921) (lf 1908921)) (node (lf 119311039013061) (lf 963865986225324078) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1130538758749208632) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 8781623053369664536624) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 9076861030542101807152) (lf 90119)) (node (lf 11745468587) (lf 116556688949315) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 7379517383576880857140) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 138002669535300) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 131953275027628) (lf 100064014286864) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135158341) (lf 13422362688) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057627309) (lf 7969786150348663422988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 6420241643651337650206) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 138546921832526) (lf 5973401685) (lf 5973401685)) (node (lf 64329148440629) (lf 8781695092272004923406) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14966579343) (lf 1008905279020490804) (lf 14966579343) (lf 14966579343)) (node (lf 1441187618913452080) (lf 94563235004460) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8523604047) (lf 1130493676490096662) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3359055) (lf 9003056044246666379320) (lf 1335443)) (node (lf 95119232770189) (lf 16913031292) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 112162266251316) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 1130538759688732742) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 14362001424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 14362001472) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574767) (lf 1107999866938638348) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546408279781031942) (lf 89620801503262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564851) (lf 918821190502973470) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 15033417824) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 8707655917696434176020) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 5235040320) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 963864886713696300) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1130511269615927332) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8707836070477622345764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 972891882009591878) (lf 11074183301)) (node (lf 131403519221927) (lf 819741997224149008) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1135006070600597556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 1130538761970434152) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 94562496643088) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 95667980976156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 963880279876485192) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 6789077437138304417806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5973155861) (lf 94568939257900) (lf 5973155861) (lf 5973155861)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 972862741059141644) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 112155421147203) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151012359) (lf 8264961095818015064110) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1098992669428711462) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1108004269548552280) (lf 13355835527)) (node (lf 26941189365777) (lf 94566456066064) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353737) (lf 1008906378532208694) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930605) (lf 9002677717688710758412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 1335312) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 112160655638556) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 131955086458956) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 8781478919489890746382) (lf 16175145137) (lf 16175145137))) (node (node (lf 85837127663780156267462668) (lf 954858789453594670) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 1071941932995690510) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 936856484699471894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416508069) (lf 123156241842254) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 900815591442022446) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 1130534360165761072) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 8560181059691454447664) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 936857586492817464) (lf 1106053)) (node (lf 15772016811) (lf 15033720928) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 100067638165556) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1130531062973005892) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 131948912050192) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 13690830912) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 9076590794773249785868) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954848892909928580) (lf 13087506460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 94568603549726) (lf 499755) (lf 499755)) (node (lf 5973385289) (lf 131955623329876) (lf 5973385289) (lf 5973385289)) (node (lf 13724904574675183108148) (lf 6493992585651732906004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1294492) (lf 12080144436) (lf 1294492) (lf 1294492)) (node (lf 614467) (lf 11543248940) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1130511268676403222) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 9076590807967389319204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 9076897063737167347768) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 138549404876924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1080962874132250676) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 138004548681836) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3539325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 1032208) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 16107044928) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438094895) (lf 5534689832924518449166) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985488007) (lf 1080950779504255006) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 1134993975837982750) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 16912466044) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 936856484565254164) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10773348927599370608674) (lf 131952334995520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 11543756844) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843417) (lf 114360216412196) (lf 1843417) (lf 1843417)) (node (lf 3473693) (lf 7969786164642314584102) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1098992671576195142) (lf 1543626759)) (node (lf 131403384971407) (lf 10603446288) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 12214337590) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110461640) (lf 1108015258960576620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95668115988618) (lf 10939269136) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772698647) (lf 9297969746852769595420) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 1080973870188331080) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792527921200) (lf 6493992582353198022670) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 153937533927444) (lf 954870334929666092) (lf 153937533927444) (lf 153937533927444)) (node (lf 8389107741) (lf 10604232734) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 6494001593950499291158) (lf 2056435) (lf 2056435))) (node (node (lf 10847144907794593103878) (lf 963882476215304259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 95662746632238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 7305739412282139934768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3260777) (lf 1108013065641574504) (lf 1646727)) (node (lf 62125695688721) (lf 918829986595848208) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898653896) (lf 116560447045686) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110016382146554406048989228) (lf 936831195260567564) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 10939777040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 10469621788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1080980466318344270) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 8560172033800502018062) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 11677491246) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1130485979774369812) (lf 16980353237) (lf 16980353237)) (node (lf 2064608) (lf 1044949472826425366) (lf 2064608) (lf 2064608))) (node (node (lf 1515687) (lf 639043) (lf 1515687) (lf 1515687)) (node (lf 119310502125765) (lf 1008901980485697582) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1130512370469748792) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1044949474571255856) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1044949475108126776) (lf 1597573)) (node (lf 59926403964965) (lf 16107044899) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 954862082686713908) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 13422362640) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 123151745400896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368015970476) (lf 936856484028383244) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 85770363232284) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 95668115193886) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 1135023662786642004) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576181) (lf 936839991890591764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1835164) (lf 1008906383028650038) (lf 1835164) (lf 1835164)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1130531059885998102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 936857585150640164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 972891881875374148) (lf 4630814725)) (node (lf 1433647) (lf 85766202163216) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9298113875234985246772) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621357445551800420) (lf 1130531064315183192) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 43431850270727) (lf 3441023) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702859493557) (lf 6641602571436743295004) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206549) (lf 138546921832512) (lf 134705007206549) (lf 134705007206549)) (node (lf 131957436268774) (lf 7231790287708884205582) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 819742003734659206) (lf 1134996726899245086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 7969885233938512265236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12148121765) (lf 138549404860480) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 810743595673223214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 1130531060825522212) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 9076626837863919976486) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 9076770970644182138950) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 819749693805658128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423038629232654) (lf 7822320307239519846454) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 936826797213990924) (lf 15906726091) (lf 15906726091))) (node (node (lf 149534722342924) (lf 5235040272) (lf 149534722342924) (lf 149534722342924)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 13690847308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194321) (lf 8560036925811680657422) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1130494775464869902) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 7969786155846221561878) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745419399) (lf 13691805772) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789314) (lf 11677466670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 828759092217905179) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8707691961886615994416) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006739467) (lf 3244397) (lf 1099009164921700462) (lf 1006739467)) (node (lf 62126769446929) (lf 11677319184) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309199059) (lf 9298122883533751631926) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 7969732107153134878732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704491029) (lf 810737553593761820) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 954848891365916700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1080981565829988430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 972891878251495438) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551816850382935736334) (lf 98960543318068) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 810742499382820908) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1130504671472320532) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9076861016248450646038) (lf 3187075) (lf 3187075))) (node (node (lf 1908901) (lf 8456355907) (lf 1908901) (lf 1908901)) (node (lf 128107668906183) (lf 116559910174766) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1130533261190987832) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 1107999869354557488) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1107999869891428408) (lf 1597575)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8265042163909842763828) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 8456355856) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 8456355904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929839) (lf 972891878117277708) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838725143) (lf 819744752982736926) (lf 5838725143) (lf 5838725143)) (node (lf 1564861) (lf 819741997895434270) (lf 1564861) (lf 1564861)) (node (lf 123159866687700) (lf 138552827412566) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 7305703368091958116372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 1135007172595253302) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 94566456344620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556802136) (lf 1130494776941264932) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522833) (lf 1062963872275464228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1107999870696734788) (lf 1613957)) (node (lf 61026049777679) (lf 85770362912784) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621357445551784008) (lf 1130538760896692312) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43433863667727) (lf 116561319460899) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 783712101364776988) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 109959619133512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131957436235950) (lf 8781316789903305113614) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 963870386419851398) (lf 783720896249823267) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 86869874950174) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1130504670935449612) (lf 1827019) (lf 1827019)) (node (lf 135805928259766) (lf 1062963871201722388) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 15369412773) (lf 13423108168) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 9297969756748374245422) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130538757407031332) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 8781541983078813581350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3195235) (lf 1044953874765250648) (lf 1368199)) (node (lf 8781505959783715618958) (lf 1008900880973791248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 112162400469046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 6789068428839538032652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 123156241842192) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1134992876326354972) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 8855401037858544992332) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 7231952417295469838350) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478020865789331144716) (lf 94568939765804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1130512367651176462) (lf 8389369933) (lf 8389369933)) (node (lf 16980549869) (lf 7305739397988488773654) (lf 16980549869) (lf 16980549869))) (node (node (lf 100617059360903) (lf 116553870327843) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 7822320302841473335342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 138002669371440) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 7969876242132420296752) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476787339) (lf 3285391) (lf 9076861061328427384936) (lf 11476787339)) (node (lf 11879702701) (lf 12080021520) (lf 11879702701) (lf 11879702701)) (node (lf 16309182611) (lf 131953610063926) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 6789194529629104635916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840616371454885892) (lf 89620667285532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 131951865233436) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 16107044942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 1098992667818098702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 98961281540148) (lf 10671546511) (lf 10671546511)) (node (lf 11806208975238779568176) (lf 8264961094718503436332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 1044936280432230564) (lf 14227767363) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027399365) (lf 123156980039726) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 891820483057057819) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 9076770958549554233392) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 936856486981173304) (lf 548871)) (node (lf 11611234443) (lf 14362632278) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 819754093462863924) (lf 15638077641) (lf 15638077641)) (node (lf 7449944167) (lf 972885277557686299) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 112155286831120) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 109959619084352) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127590605) (lf 8560081960708442816524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670533) (lf 1080949679992627228) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630964) (lf 6641602572536254922782) (lf 12416630964) (lf 12416630964)) (node (lf 6510288983) (lf 117661971955796) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300565) (lf 9076842997451894620174) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14966841503) (lf 1080962874132160564) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 954857684640202796) (lf 1597507) (lf 1597507)) (node (lf 6375989279) (lf 1130494776001740822) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 8707655926492527198244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 9076843020541638803512) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1335422) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 9298077846437966217268) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 118761215713368) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3441021) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 15033171984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 117656200593472) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856700463) (lf 8707836057283482812428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615985488019) (lf 86866653634590) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 86866653610014) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 138554572243056) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 9076590799171296296980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 116553870237760) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 123156845821996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843421) (lf 891802896575283236) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 9076861023945032040484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 1044949476047650886) (lf 13221666949)) (node (lf 131403519221903) (lf 86865713807376) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 918834384642506806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 1130534364192292972) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206178758790) (lf 95668450738192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 810733699129049116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 123158724870216) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 936831195394785294) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 153935386165268) (lf 94562496806956) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389107765) (lf 963857190132301854) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 6493992586751244533782) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 112163272900684) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 100067235512366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 138002669289510) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1107999868683468838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 1062977069367787624) (lf 11208417415)) (node (lf 62125695688749) (lf 810743593928343568) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159329734856) (lf 12214452278) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722466349) (lf 9076464693983683182604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 548880) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 9298077833243826683932) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 138552156323916) (lf 135804250415255) (lf 135804250415255)) (node (lf 16174948529) (lf 9076626824669780443150) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537312397) (lf 1008901984982138926) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 810742496161595436) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 1130534357884059662) (lf 16980386013) (lf 16980386013)) (node (lf 16980517089) (lf 9076680872263355498518) (lf 16980517089) (lf 16980517089))) (node (node (lf 1368229) (lf 131952334995534) (lf 1368229) (lf 1368229)) (node (lf 57730333745221) (lf 7896125293534955274286) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1130537658700693552) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 8707755012281399296048) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7969885253729721565240) (lf 1138821)) (node (lf 15771984011) (lf 15033172035) (lf 15771984011) (lf 15771984011)) (node (lf 5302231115) (lf 9297978767246163886132) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 1130533261996294212) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143965709) (lf 3309941) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 524304) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1135019264605519936) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167116) (lf 936849886958518284) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519248530) (lf 1134996726765027356) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499739) (lf 9297933719155262193694) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 1080980467258097748) (lf 6510288969) (lf 6510288969)) (node (lf 112434676543674628493180980) (lf 936838892378947604) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15033680028) (lf 13087703092) (lf 15033680028) (lf 15033680028)) (node (lf 680003) (lf 1135001672419377196) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1130512368188047382) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 936849888569131044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 936857587298123844) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 138546921832515) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 12080234548) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 138004682899566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573477) (lf 138546921832464) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 131949851967552) (lf 134704738771093) (lf 134704738771093)) (node (lf 110620845065368920025317422) (lf 6124985643284297842702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 86869874835486) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1130484879725854732) (lf 680011) (lf 680011)) (node (lf 69826975162455) (lf 7969876226739257507860) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10773348923200854310916) (lf 1335360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1135001672554086444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843409) (lf 114360216150052) (lf 1843409) (lf 1843409)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1107999870830952518) (lf 2617368583)) (node (lf 105015105872015) (lf 86869874556944) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 100064014368822) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 1130537662861443182) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988614) (lf 4496818192) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424767508519) (lf 810733703289798684) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 138551887888456) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 936838891976294414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 1008900885470511148) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 1134993975972691998) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1130484879860072462) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 8781397859094644441110) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912192639614982) (lf 1080976068271767619) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 954858784151830574) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 936849889374437424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3309929) (lf 1071986467645800556) (lf 1646725)) (node (lf 35737416605713) (lf 95662746484752) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 954863185017077814) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 6493992581253686394892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 8456265744) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 85770363322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 14227767374) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896979) (lf 8781532962685419290638) (lf 7986896979) (lf 7986896979))) (node (node (lf 14832345229) (lf 13087653934) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 8855247897879028072492) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1130493676355878932) (lf 14832803997) (lf 14832803997)) (node (lf 1966304) (lf 1098992668354969622) (lf 1966304) (lf 1966304))) (node (node (lf 1908903) (lf 1597518) (lf 1908903) (lf 1908903)) (node (lf 13490512069) (lf 11677581358) (lf 13490512069) (lf 13490512069)) (node (lf 15906709733) (lf 138002669436984) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 1062963873080770608) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1062963873617641528) (lf 1138823)) (node (lf 26941055082509) (lf 16107462768) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 1008905279020466228) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 138002669551686) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136196747268) (lf 3277175) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 13690830864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 131948912164928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 9076680866765797359628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563219) (lf 107212853723164) (lf 2080563219) (lf 2080563219)) (node (lf 516123) (lf 783713205037154334) (lf 516123) (lf 516123)) (node (lf 123709622509769) (lf 123159664394326) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 7969741118750436147220) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1335331) (lf 12215148598) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 112161729380396) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1130534358420930582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440913) (lf 7969885242734605287460) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155205) (lf 3424599) (lf 1044949475913433156) (lf 1155205)) (node (lf 26941189316623) (lf 954848888546885648) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 8855401024664405458996) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040712) (lf 1130533263338471512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 774704902110019612) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 112163608428616) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 936830095883141134) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191810515078) (lf 1134993975838007326) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 918821193858514974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1130500272888872972) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 9076689878363098628116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11611185285) (lf 10939777088) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 1130533259848810532) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 936856485773213734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8781695123058330501190) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 94562295316496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920480632667160590) (lf 109963377180726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040943819) (lf 7969633027961332547596) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225005488064806924) (lf 116553870237712) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93694038668630720082395158) (lf 100066027552796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 112158642389068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194289) (lf 8781397854696597929998) (lf 16175194289) (lf 16175194289))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 783720898397323308) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1130500273023090702) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 8560081966206000955414) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503581351) (lf 112161125810252) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 1135002771931004974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 1130504673351368752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 9076626843361478115376) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3162479) (lf 1108016364176457838) (lf 9597722763)) (node (lf 11216124835161333678124) (lf 95665967710224) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916691) (lf 963870384271835190) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 9002749775282748817420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704687637) (lf 89620667170844) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 14362001486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1044949472289554446) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960965571011592206) (lf 900818886352986164) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 7379517379178834346028) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1130511268542185492) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139))) (node (node (lf 1515697) (lf 1080980466318344259) (lf 1515697) (lf 1515697)) (node (lf 14564270279) (lf 954858786970566702) (lf 14564270279) (lf 14564270279)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 8560262124484747264048) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 8781623057767711047736) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 131952335110256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285601153092) (lf 109963242962996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257863) (lf 1130533262130511942) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 14227767312) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 1080980466318344256) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897103) (lf 1044949472155336716) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5838921751) (lf 900809546275553310) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 8855256897381701435422) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 14362329174) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980628) (lf 936845489448812564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 417827) (lf 100066497904694) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 792723704772952100) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 1071971071530221604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 9076770969544670511172) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 774706000279355408) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 131953475846196) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404873) (lf 1130533264412213352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81604190059559036492267526) (lf 1335363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 7527055294175667142684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 116561655005256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131407344877742) (lf 9076464695083194810382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825393685) (lf 783720904101576748) (lf 3825393685) (lf 3825393685)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 135805928128694) (lf 1071971070456479764) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 15369281669) (lf 13422362691) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 819750793988456494) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 1130500274633703462) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 972891879862108198) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3228003) (lf 1062968273274765400) (lf 1630343)) (node (lf 8781505959233624260750) (lf 1080958476085461008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 918834387998048310) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 123151745310736) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 109961632350236) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653084887) (lf 117661435084876) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177937) (lf 936849887092736014) (lf 16175177937) (lf 16175177937))) (node (node (lf 10478164980977407000588) (lf 95668450885678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 9297942734051098345516) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 138002669092878) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 936849887629606934) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 116553870327875) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1130522265537675312) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 8560172052492199690288) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624270987) (lf 3342703) (lf 9076870070726705397868) (lf 13624270987)) (node (lf 132503030849709) (lf 98964502642704) (lf 132503030849709) (lf 132503030849709)) (node (lf 8929188018558074372242) (lf 138550679928886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823917) (lf 7231916387398939181068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 85767142006812) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 131949851967566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1107999867072856078) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 954862087988478004) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 100067101294636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 1130533258775068692) (lf 6376054863) (lf 6376054863)) (node (lf 3326211) (lf 7305703376888051138596) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 131953073193006) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 8781695110963702595632) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p33087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4442902c47309f1480e37885fd0bad480624683a0a3ff17f42559196a15f0e4485751fd807e059c8dc51fb85aa47c28fcc7f910e218d28fbc615099e0f2a17ac62900be0f6a179c2f3064a0bd28fac037238547ce0268075001545fe0cc917ea3e3066c8f351ef83360b3c0e7919d0c7547b60cd8237039a02fc3e791eb912a1e428f4c4e507b5479e3068053039d0f561c983d4859301941ec42c585920c7c162472986e6049c013820b0186095209ec34106760cf45b94139827a006409c472381c2042a34cc7290b7e1c8a34ac6990b7a1a528f2c45f0aca112a8f1c7470aba02448b8866b044622a43ecc8870fb147863058638a3bf1f2c40881cd017646ba8eec6010389476e17582e303f94766252854aa3af01dc05351d58de21c828e9c6f10bfa1c828e8c37305d9473e0708136a39b02ec3538efaa15709043a490aaa3970ac408551c98c1618347dc41af833200b410e81aea38f038408851c582120b0a8e1c07701551d0e3a5876c8e7f1cfc2e38742a3833fbc7f886c31fd946fe0d181e38c56078a3fbc31b100e1fda16cc2d9237b22d43f7c89b0fdd46ee39e873b05d613da8dcc077015146de23a86fca36b01dc06451b3834a081c01351b1859e073a8d7c619235b0e2c1e451ab8716015c1e5470f8bd606cc38791a98f8a223643e888ca34f0a2c19b51a5808e04328d1c1a30c4e175a8d0c8950fc9467e31b81cd233b20144335151803245428cdcdf9053636028ccc495114e20ce44d883291071d1c4415197872210048cac03d0771464e2eb874d0dee152a8c8c31b0ff622c43f9518f86c20df2451c8a30f071e0c4278596a31b0cfc1bf518b86821d528c4c389073d397e01680351cbd461e44e8810a30b06640d747558e8e1d528c1c05b00e146063a686f30a9545fe14d85e1006206c28bec5df07ce18e28bdc0e1021902be2078551084102b6056800f015d45a68b48596a2f315ac1d28442a2ef05441b4811b02f145d60a8836d017a05ea8a4c361229145ce38c87130bad45c61a5866b0eb145be1a0855322db15dc8b5c59922d30e048b3c85510ae200a089c55d0cc6220a087c10f0022044a8b2c0470769458e32b8416885301ec21480aaa2bb01a48ae51618b321d948afd09910991e9644d87a4a24b16ac2729124a2bb0e4c279862907b9456e2f983b2a2b31b1c303863aa2af17840d7512d872644b2258c4a30962152a8aac17d22a704dc8a8c01f019144961f8851e800f001c0009124a29f0a4c19b514d85160bba8a3c17d228e031a8a5c047022145261a08380a28f007c09b5145913a219a8a1c5ad032544860a99120a283421c572913f81222ae289ec0e1027544ee239854a911f44e431c4877913a21da3bec77d111d35966b38d650a9544e63e08868a26f180402483b6a26b212c406513382fa04d400f80c68f83227c3e0513182fa0332897c61f223944b627283f107b544ae0718336a2530384856c045057a04423e4c17d21591e063c087c8a24f056404151258bbe18e487183a0907b21f441e512380fe0322890c54b064605c288fc39307ad44761c983d8a23718943168256a2230e4c8885105836e009a3d9d1050f65446634d825aa22f115488ac7870f711d4e3a38752a15b032400f8134905742b441551138ca61ad2888c62d07b1443e0d181e2a21b039c09a510b81c204d2884c20504fa096a883c15b03294416458884ca207041c0808026a203081412d50ff8ad612ea87ec39307b943ee8748598a1f30e4c31683dca1ef068c31681e2a1eb159422f8442a1e7062c599478d912a1e32412c8b1104921d644a8874a1e3159422150ef8dbe1b8436d8feca1db227c4054835916220d2875c79b109d1e1e3c3882a8faf22943eb50e9a14e213a41cc85710711e163c28836a1cf203442587c6a1cb15c4224483b9016227c41d50e39016227c434488191021b2a870c7eb1136229a86fc20504ad437630e864ca1b716ec39e50d98b8e173435a50d78b7616f435a50d58f5e22aa457c6230e79220645788b1110122163c38884a1770d2485d50d38e9216143518760a1a30bdc195825ea19f06940d38336a19b081411750958e921a8c84a50cb8826152a864c74b06ae1a343af50b18e8e42c2863d0b306fd1ea63fe879b914a1ea23c4c80301ae1e243cd50c5836a0d3c11450c3854e43063fe87e9914a1fa285fc395072e152a85ec0ef0dfe12f285dc5610cca1d6285cc28b216f08141a78336a16b053c2b08160a167429c3fe50b18ac21d5a857c5fd077142763df8805913a1f2a35ed09107051aee35d85c50d79033e05c909c819b033400b80ce8f171e2c40247df8f161f7a42dc7490b0a1d923bac77510b616e2855d0ab0ec942b644388b6a15722dc3eec8870fb91f6e45887daa15311cc25e48838d961d6444190a7914a228a852c059019142763a4909ca147054413a8363070205ec850c7fb213f22c43d9509d8b0e054435183710eca05ec84dc8b90f77215c3dd5099916222ba84bc34f045542561b285850eca424e1c09091915e22c43fd508f8af215f459d508d86c20cfc0a782630702023440181630f5f1e243d7508b81ae42263d488a50f29421e8438b97011e2982843c08d012a2a5a1c2c5790b310e0e1c28309070542160a78555067e05822cec4110881166e2ce85230b35420e17f835f0705) (ReplayFast.packedGroup 6 0xbac0f152318bee48f2917c1670215483e26483ca9087066c9074837906e226c421522d8c1a46b290dc5df0c0e1b1c31b47838f0620c28f4c6f10bfa491a8efc5dd23c143e606e86c10d921b1c7ce91131f3d3e6e32a854a8c9f01ac87c43cd8d9218da06ecf9b079a187c1c980dd07be193a277c4ef24ad21963ea85b90ff221928d7c06923d145861c9806909e60f6a43fc56b0979193e02f83d88b4315ec8b043cd9f3607ec7ca85a100ba3de430c80591d9e016c7a4804b07163e6c7c787230faa1fe440b887f1f32193c30d861d1f3e3e8c22884cf079921fe2d0805b02863d22327c5a100b63d247c7887f1f023e6c3278f930f2249e243fc1f91f35193e2d0805d1ef2016c7a48f8f1f2a186402c8ecf00960e2c7cd87230faa1fe440b864f1f46133c1e684511f3e21fc32390d690ff03741ef8f9b10bb1b4c326464f8b42012c7ca805b1e9201747bc87230faa1fe443f80591d9e08dc30c8f9b0c9e17bc3238f9d24fe114432886c50d5d193e2d0804b1f2a016c7a4805d1ef21c8c3ea87f910fe1f3444f885d00b23b3c11b86190336006c00e838b01ba0f7c7cd864d0c9e1bac3788fa10bd216e436986db235d193e36085d70c9e49a4916487b8bd2124c38645a19f3607ec2d047f3912a21ea3f0c21b0bca107493147cf87be01c22d0cf951f3607e42d047918be61fca2d0d1df1ef2186402b819b071603741ef8f9b1f02486c93a85c10b8617cc2f78f931f3a497c7678237246607343e687cb0f9e227c44e889510161f843c89231245e168478780e10072009c03980c108a249fe86b8f9e8b4317cc7c985d90b4200cc1d1522f883a48ba448c7d50e1a1fe4448527d82fa04da93ad1df1ef23e0430c8057033603741ef8f9b24be3b3c11b81cd0f961f3c44e88950fc21e4491992310c9a186c7cf8451018201d4917525580ae495292fd21b01ba0f7c038800f24bd49361818f0ea467034491752318d8203741ef8f9b0db609e47ce821b245f49b4739522b807a01c290dc0dd07be0c0c7c792791e91477e0f78f9a8fe712b491843ff91621fcc18d40dd81ba017c06e8f9b03f60ffa8cbd24d232e3e4a8d7cf9f0ca23e728d6c19b2455454e1a883368f1f1bc439d45a18be617c42d08f9287ff3e547c7805b1e921e3c02e8f790c320164767805b1e923e3c1c5804b001a006400b8db11b5a102409f8f0f03f22a5492e91df1f023e8c44e80d1101239cc1ff81671f2604340548481249a10641ce47f1a49a48ca394c61108a246b2391c2cd246903767cd927701b90c0e01c807081bb03747cd81fb1f2a3e3c93e8f49071607bc0fc8f791f02066c02b861922a601c4204864b24360c0c1e5881510961f4c91a81cd059608dc917910a860713147bc805701c204ec16592350faa1fe440b91af0f9622743f891cf1f0205f476780bb01a239cc0b3872305320c0c13a8a1714361ca45ff521b9f1e49d47cc51538c32015c0cd800f002200dc73980d11d9e05f4063813522a608d4165921b102949f602a838b03de3de430c82cd246a1f543fc8817079613247cc840924f701c401c9279827e3c3a06ecf9b01ba49de1c9861f07f20f62925c73524961f52261c4af0a4112fe25f85350985499e02b9266a4eb0514787478f82863e6206ecf9b03f6037205fc61900ae066c1c58075046e47cc3bf877b0eee1fe4425889f102e1f4c3c783cb03a2048c05f524387220ee206ecf951f1e07bc0fc8f791f02015c30c8a95081201bc7cc8143028a3d2478780e111ca23a401392751ce60374767817d22a6442c9218814a4eb01cc7c08f7902ce01dc76791ed24e705cc0c65255a46a46c416592551f45486e90d81d08d7316f435c52718a8214f427a40dd8c32015c0cd838b046e01d40e691ed0f9a1f540b9889f0ff21ddc40b83cb098a473c09b8f0f01ba00ac005526f86420952936c03700e149ae16681cea4b30e440219258a4d31144357524d895a12bc9268f92a4cf489492d91b1833646c2932c39f083a3e72931c6510cd949860b3818ca3d3187c1c983f523d1497e0be80c8a2a70e2c1e584c522a549761c582d523ee48d492dd21b1029496621e83b6887710ec216854aa4af13a42a5525589ce04ea921c84b0596490a929c1cd24a308d406545a189263e821ffc3910be60ffc02183b7077210ec216849f0a96137c2d0851ea49f059c01f80a8a49b17a47d0524b8ff22262406c89f10ba16e23bec77d101922264449249913a224a923c4b705721c92922c077019546c630b91b0a4871f4c91a5241898a0b2c09d5231872248c291fd20b0d1d48f6378875d0e3d48ee3cd87b4a473083419b52378336185c16a81cea463011c9185235833618640e75233890212b41d08f92a4630ffc1dc522f82fa3b3a916c6d31f3d48ae11b81cca453205490d81cca44f059c01f917aa44b0e2c30a84c7079547267bc819b2392488c0fb8f81046e1b248fc81cca44747247bc8f491f1e0b348f887d50ff221c431a86c10b5a1dba8efc19b23bd47e68fc87d4a44316b428f521f823e0f2a90ec2b90221486e42587d2a43314f422052178bb618e290ac6230e8a13862e686be89b7138426d854aa42718e4908d18710cd483e11c81cca41b1d74348920b8b9a1c7a904c3890bd2122c1d051959d9e05f409c44fd87260fbc8ca44fb89f614ec27e520780d6)) (q (ReplayFast.packedGroup 6 0xddc1eb87c91ce6082c11a8f811b5a3b3c12d808301a2105413d86c10d690f5e0928dad1b62489c03d84810a961c3425a8fa082d70494119862d0726016c1ee84f109d645747d181ed1f1e481c1fb8f99028a3c3c07081a30072009c06e83ef1f26177c1c483df1b5a36c437586ed1f4205ac2a5841500f6175c73985f7005e49920b5c16b096a45ea1e4c6ed0e1908ce06e83d707de3e4c1fb8f9907be3de4306819b024a016c1e4917d1e1e21a4433889f113a202c3e583d91f1e08cc00081cd046a07dc7c082371d9e450c06543d981ba0fbc7c985df07be18340cd812522ba3e8c16792830396013c11a91311d9d0f5e7bc8393024a016c1eb83d909ca172c3128f991f3e1f547c780dd0c1a0e4c092805b09c63b3c9438f9307ce45f41e488691e1e227c01c80e11016450c01347d5824a016c0a2924c89c7049406e860d0336016c027823d039a1f543fc887122fa465a1d0c3e7079108ce09280e1007203742ef83890741073e306819b2502073a092cf49024a017487c8f8f027e3c3c18190f91f1e3d240a18f9907be0fdc27180551f2908b61168321046543e60f681248f430fbc88e41259e9203747bc819b0c1a014c015805f23d204947cc81411e1e07dc7c090f923ce1f543fc8871113247c48e487a0a3e30374015860d23e143e606e80530056017c0fb8f81024a3e64306819b05aa3e8c31490f91d9e08dc0e687d50ff221c488e80dd23e30fbc8be8f92a1f300ac314803900be0374306819b03ee3e0403883df07de3e4c2ef90f90c6e21a4433889f113a202c3e59253228700e406e85df0712007c03b8e73005e0e861d09209090248747d047a1a23a037431486251f463e7c36387350b6618d2092c0530056017c06e83f7090e3e8c16a91f10fa221f43d091f3249a037c0928173228547ce1fb805f072613141eb51c9872647228f4cf491ef2014c8f483df1f1e3de4029802b00be49ea8f4c4e31f323d240a18f8ea393131426582f51f45451602f911ca17300cc90047f182ce042c00f80a689c700ac06e929f090e3e8c30484e321723e7c3f88f79106e4a3285cc3f71f3b017c6d5c62522391fc61fb920689c7037401584871f4618241fb929f00be3e3c94191111ef1121e1fb839309c60bd21dcc6530d1d00ae0158f99090e0ee4787814503ee3e3a1dcc3b91e92016c06e8f9500563e641f287f10c1600e40708dab0bba177c7d08f93096e044415c8f8f24ce49047d1889d10ce48f2174c2e902fe04d26d5c3b91e92038402d80dd1f2a00ac7cc83e50fe220463059241228a4782243c0dd1f2a00ac7cc83e50c16121c44e88670c76485c8ef86c11f3a3e843ae876a890f00ac7cc87f101ba3e041dc8f491f2a0f940cd860b0716121a1dcc0dd1f2a00ac7cc83e50fe205040a1881124ba3c3c7c785dd0bbe3e8c7d091e91f2500ae6d581f71f020ee40158f0e8eef17e492c402ba1720f7c06e8f9507c63e4c01e91831e92037c3f880dd1f2a42e41f18f93007a0f7c94f81c70336182c1c5807100b23b3c11b91c9039a3e743e685f924b2227c7398777005647ca1dcc7f101ba3e047ca90b907c63e4c01e839107be4a7c30584ad077217e47ce92950d923d2431a8867113a1f2c8fd928b1f4542e66d5928d21723d2494f87f1033603747ca860b07164784433889d090d42e694f87f101ba3e54408c19b0c160e2c8f08867113a1f2c408921f039d36be1b990b89b571fc40e38f9501ba3e3c6d583df07c63e4c01e8daf1e1e04fc8c18f489b5f4a7c06e9295244536ae06e87f11f1e4a7c2808f950c1636bc6d59291250647847878867027e22747a4839f0f96016c92a8f930022100403847f181ba3e547bc805d0fe20f7c1f19197a4563e4a3f8cf79253a07b4787805d1f2a3e3c3f88f9902863d240709297102a212c437928f01c200e406e860b04c245f48ef91e10c76485c7c98fa10bb21b047ce8391096e4834913914b069e46cc11447f19e1e465c06e8f950c160e2c8f0886910ce227c44e880b10220f2c26285ad0a3a12b43f88f93005e39cc0b38194a5430a64088529d9ef207b47c781451f324a7c2d6929ca53f03742ee85df1f4247fc7c9529d81ba3e54305838b23c221a4433889f113a202c40883cb098a147428f848108023e4c01983a0a51703748f882cb25154a6e3fc87d4a47b03741f2860b23c2477c90b85d91f423e7425b923ca5330ddc0c9524183360e2c3e58811039e49041e5529780ba03741f2860b07160f2c91284c51f460bac09d52958072460a949c413088d0b7616e8336a523465c06e860b0c72219c44e87cb24663d2402d80e124a94a3e0f58f80a32f03742ec85df232d4a360fb8f80a517066c0e6823504723e7c944c62309c222ba943c03d250b0164038519f801e032a8cac6230e7520de0cd82390d8e467a248d19d0c6d121e3e58811039e07341e582cb046e13148ca43c9806645f48719200873f00cc1c5886910ce227c44e880b10220e7c1d083cb07921244243857f081e14c441b84d4a50746c4940d19d0c71455602d9154a4ff150427f527989ca488293ac49524d7213c418c8a5106148061c485df240149a63d4837aa41f0e2c90751d9a302152c074847e896712cc8ec525f833608f40e6525787120e82923c19b039d48ce0cd860d24d548a60cd8729047a48a20f1c0670346) (ReplayFast.packedGroup 6 0x13c01885eb03621efc402925103f241f2928d22b2466016c7ba524d87be091c784804f0f8e3d1483d81f920fa0f94306905b00be07dc0f890291f4e45fc3df8805039a08f4920cdab20fd48f682d923580be44ba3e3d23520b6017c3e3907b07ee0c0a91ac2471e1201443e3907b007207ac7e59235060607dc02d81f903e240a47ba907d1f4e1c8c2f087cd0f8248f41f1907320863e7c2569081076a0a7421a81b1005a3aaa91ec2cd039d48d63e3907b245b101483947c78072091c78487c71eea016c070921f20b6014403883df03f207ac0f8907d1f963e9c2f08810a4531f040d8521f80b6480622580708f8f07dc236c1432051091e02c81f903ee41f48149201208648a412383e707c641cc83d905b06063d14892813f1ee9091e9149201208607c47d381f920fa091c755802d0bc207dc81481eb0f8e487c01c90730d8211b2914c3df00de1f1a900c1f11f4e07e483e85e1245207dc81481eb1f96016494383df07de416c3b98057039e219c16692011eea007c40852298c1a484a3e3c05900e207e40f5907d1f961f1c306801f0ee6219c900920f8896416a3e3c7c720e544d684084af02211f1e1238eab03d607c47d3802d0bc23f2c306805900e20fcc82d8057241e01cc4088f7488db3d148bf87c7226a4624403841920f616a4236521f805a17847e5860d20523d24839886910ce43b43e0925722fe06c42408f45053200e490f9223803e044290fc03900b2480482d921d87e601c2123d07300b200dc038807700b2091c83f860707be0fcc82d920f2402484e0f58fcaa41f219c3b9520d8b5e11aa901c3a11e89091e12380ca8ee707c47d385e10c71112e1f99072888b00d492b81b109024a82090c4450a6e112a039c61900ae066c1c58805230e480440583cb00e604843b952018c32015c8fbc80523e749440e651f18d0a1ba28f7c627221d47b61ba82f0a3d711f437c80eca3d3015490751e78b2e1de442751e38a0e2a928efc2930fa9477610685d6a3b3132c39a51cf896e0eea8e5c5c50d1d438e03c82108c67438c31951c98b22064a8ddc4b9022146de02d91cea32f189487e517580a648ca8b8c563097545962b1854aa2c744f4786516182ce043a8adc5df0c71455e2b28440a28f177c0e75143820603b289bc5dd0c7144ce2f49256a25b3e0c2658f8c81830c7417b400b8016030287cc03d0be60eda87bc03d21a3017c03850c9851a03b27c0c48d1f0142ee30e878ea1730a44076400ba3d6002a858c56b1f4712ec2a084429f430edc1da85fd097918f613890948c77219c2d8c63d0b6218ea7cfc4b7215d3e6602f911e914b017c4524f958826449a6d3cda71b52152a7c9c37321a13d2e16682cf1e95167e2cf854a9f1f01ec216875e9f033d242ef803310d243b492b4f79809e48b27a4c5df0c6d3c3e92d880a9d9f1bc48ca4e738bba18f272fc5f9076d36c611b88b09b5b43648ca48b1902e4a6c0e648a58c3e0f6a44fd0bf23b102fe06880be913b18ac8dd489b809e47b244bc60d23dd1c3e0cc870e82271d1c08947f1807e1fc241bc60d106d0f362ed83cc912b183494148938c2248a2445c34b23c5221e030913290fb01848a347c980c21f22092c391024921c61f291de8fc31b143f0486b8722480a431c05724b921861c591f68e47015c391485f81c6472a42bc19922ad21563a3917082c3053c0b0417582a205d20bdc15102f51d6e3a3875a835b06640d641b3833206ca0d5c199035506c60cc81b082c7053c0b14165829e05920aec14f02b9057e0a7815e873b0e241ce43a387120e8a0bcc15102f105de0a8817683a3066c0e841c9833607221e5c38b079507360cd81cc8397066c0e547638e921d8a3b0c7490ec1212e3a390ba8eaf1d1c3ab47598e8e1d623b2c7490ec9201e1f390b88f7b201c3de47b1900e1ec23cec8070f391fd642b87f49047215c42a47f990ae208a3bfc7f90efd1dee425877a902b212c40a4821910e208240dc88710351e6644387989033226c40c47eb91361faa3bcc8a50ef10c6e452831a903f229440f483f916220fa3f6c8b10fd9212643e88968ee722743b945b990c616e2423c8610b71211642f85b88a6321242984841908a14c241fc83f0a611fd642385308ef32104298431b8fea0c6a005c77900151dce3b9800a8ef71dec005477f8efe002a394c0510e51202e02b923485eb0e4c17a42c987260b223f2c1a123b91f563a691b6835f179c0d747cb8062397a3afc39522c51bf62c391748dd70e448b2465d8722456a278c069225903b60ab80ec89c71d3437e4211834a084220bc395082d05c60a98170838b06840e243b587220ed21ddc391077512d63a7865c87b70e4c1ed4297834e0a5a23fc39708fd06260aa818887bb1d2c3af43d9869a42c21dbc391076d0ece1c883b287af18a48b0406b80d643da1e3c391226d09ee2b890c8824b10d41db408386560c9c177402b81063e5401580571ef20144767812500b609ec3e4813103a6033213dc0831f2a00ac0288ecf22aa0492119c60b0716484c1e3416b88e613d206ec3f724f1020e092805b046607b47c7920707ee3e640a28f0f007207ac06e915d1f461824316839307ba13c427584c501c2068c01383ef1f26177c1ef863910d2219c435889f113a2254405888b11261f940b5873505960bf417f90f72216))) (q (q (ReplayFast.packedGroup 6 0x208421147a38f361e8a873c1d304a94206034911e8f731e643dc42dd86e60b7412f48a587f2229283ec035017e439c90450738c32073282dc0e3052d410e030927c9b5701946d55029892644ca802c60d22f906ae14d81aa89bb180426e44458bda11127e5c6f5052d3e9e02183b49f3f17847254f758c0201241dd475f80f61d7a7a2c7fd06fd3c26072847e9d5717342de87249c9b1b0423444dd8092490a26cc4dd09b2152a44dd0ed10d245f2421c0471f3d10d63098842873f131487e40bf853a02fa123c069225d045e2f69188817f17ac0d84073882212d2025c0bf00e6012c82d805f07ee49b2025c1172052012c30582468097045c814804b048f07ec83e404b80e600dc05f81172052091c802839f002e017402c8fcb1e123de43e687c120e610140f98fa700960f8c8218435076a02ac25682131e8a00c442b404b817e091c802839f00ba3f2c02c8f091ef241cc20287d3102a012c1e584c50f210e7e039803700e248b405f4073822e40a405f8247200a3aac1cf8f7503e607ec0f68fa720fa3f2c10b802d0c1a014c42b87bf100a46b4784805911360f7c1fb807320b5226e08b902903da3f2c1239005073e3dd402981fb20fa18340f98fa71d5600b410b88570f7e20148d68f0900b2073411a8811a33e01c21cfceab022e40a4123900503e607ec0f68fa720fa3f2c2f0860d1c961efc4028f791e1241cc05f8405073e449482d47918b56147a319c6332311045e05f889b1f96045c83e84090f22186491e479190221e42725c02d042e4612408c0bf1c963e9c2f585ed1021392e08b81f520f91e4608b907d11363f2c7258f75039e1f343e0879103ea3e9a3c8c11720fa02fc888904323fe1e448408f45053e3932888c247200a02fc01a91f3036246147a28299053a085c8408eab095e4582725c11720fa091c802889b1f9602fc8d7905b00ae392c78491ad0f9a1f04888904303ea3e9c8f980351e8a06c401c80e105320a7489a51f380660a6c0d85111822e41f405f91ff0f2242047a281f5053e3e9c726c0310361392e08b907d017e46bc82d840911363f2c1cfc05700b6091c8028071001e00a401d80371f4e3aac10b918523ee1efa0e7c053059a491a08bc247200a226c7e580bf0c1a073c82d805f07ee045c725863510ce20141cf805324f23dd2725c0bf0bbe1774408d04323fe42021cfc60d039a08e492041cf91363f2c30680bf00ae073c82191ff080242042ee907324a2201443386350d8216a423541cf91363f2c02b860d017e14047258e4d0bbe0f8c8f081cf059a3dd41cf805b102203847a2489b817e48b40f38fa711360a6c7a2907b80ba0c0a44dc1ef20fa226c02e8070913700f401d90431f4e177c02e8db11136444482d4db1806a0f8c0d8913923c1226e05f83df07ee100482d904323c200d4914886890bb0d3c8664781a35a46748be444b8f8221a431b4125806a17b48f9829b101e1e040d840bfa0f6091c802812520b636c47d380bf005200f401c803720863d1475583e1091a085c44d40bfa0f602fc092905b1b622174225907ca3e7123492b444b80b6112c038485d9f4e016c30583e50bc248048f990290c7221a487687c122fe3d140708071088a21748215201848e4014014803d007200dc8218f451d56123410b88b0a3e7178402d807103da3f2c02b83e50c16016c42e8811208603849014db1824a416c05f907b03ea41f46d881e71f9536c601d83e500b6015c6d88f4501c201c4408885d0bbe410a6d8c03b0c16016c1d0904300e221761fe9072824b02fc02d907b048e40140928029007a00ec01c803720863e9c7a28eab091a085c42e8217116244bc83e48b187ce226a42ec3df1135049690f80be822f1b1c92040bf822e416c02f80bf1d5600dc90041179eea045c784804d017e3aac83d84c910ba04947e581ef20fa079c30583e51f4e0f2c2f0920e824b13240268037048e401411b8619116241f46d884c907960f8483990430be60492458c61907ca22c41e5485d87be3dd42648f09009a112c83e860b07962054437907307fa45f4821444b880e41ca08bc0bf1d563dd483d81171f4e21741ef91f31f9607bc83e85e10896416c02a84c90c160f2c907d21123c147ce1ef920f00a601dc02c84c90c320f2c40b929b23e5217605f8eab0ee70164936446d8c36217208bc1f308d902fe7ba907b017e3c2408b8772a0ff00ec038477380b21dca525c03b0459226e2f6918521ce495a3e3d2110795045e05f8f0920f60f7c02c8f75048e401444d8fcb028640a40f981fb1f4e41f4016821710ae1efc039920e817f3dd483d8247200a01d406887c7017e05cc08b8fcb113707b42364117848e401444d86190c1a416c1fc907c817f1f1c1ef8247200a03447ba907b0896416c27d84c90286292c814811720fe02fc0f68fcaa0ff00b40f98fa68f8f091c80280d120f61f1c54a8f751f32416c1f2814320fa07ec81447c79eea41ec27d805f0ee701c401c81411e89091e123921289e3017c93b4247848e1f1c7a281f903ee07c483e90291f4e18348bf91390ee5091e1238f09009e1f1c7a29073249a07dc8149253208600cc0f88fa70bda0a6c0d887bf100a07e483e860d24660f8c0e68f7520b608f4278862520fd494e92981f11f4d494e3e38f4507be49340fb902923fe420414f82471e12) (ReplayFast.packedGroup 6 0x31412c53ab8416097a8eed0cf23ba0cda5adc26904de2d6a5e2c36117894ea63d48382911709bc4454bc586be2f129d3c28f066d4e9605b817aa74716fc2dd8740a6d34da416353a1a66245da9cfd0a106f54e7602183baa737007c09d53998816017c87e5397874a11029cac07d04214e4e05c858702f54e46386888d108d4e3e0848170a71b09a48a4538b81224aaa23ac47509714e2604880d6a70f0824039538586be431a9c1c78b06fd4e0632582810dd14dfe1aa80a5045d222e1a08855111622b418a937d8f160e029bdc375066d4de614181b5268a0afa9bbc20909694dd61a781b505064d1416353738a8211029b8c34f021202940b852b58cc64ad29b7c56125a94db61029096a6d7212c2b090d525a94da61958230a6cf0ab4118536582ce0afa8f6c28b23d9070e1a7827f03864d76102822aa6a31ac435985d6a5bf15cc96f47818c1a1e022d0c7490b414c0e1a09302916300d44584db18bda36c28a3c3e7228d0ece2fe83b2a51f0dbc947534384fe4d42973c58525cd48f62c4923ca4270d14909525b869e496a0d5c031035546b602791aca6130d2498451f78b124d728e7c36b23ed41ce1a69342822f00d408b502980ae41ca41cc559107100ce01990288eb70d2c3ad486180aa2182308c4510d8a184411d86510d5d038e15880e2a1f317f48e747e5880643e2024c0490fc94d8e2a88598a613157c98453618abe49a4984535f820e05c29aec3710ec549561a685610f36429c0b0925507b14d6e2ac80f5069a05828e8c1d323a147de2c091f6a5b70cf4137837a87670ecc2b992daa6b3156c96a53578b12427c84c817905a21d8a9a0c55f26814d562bd8596a6a74d442eb874d051e42da9a8c1d70d66437a6a3c5770aaa165a6a2cd471a8a152a9a7c17b0f7203629a6c583023a05e29a5c5070b354d262cb915f0ec5439e1b990e68a63103c2ab8530a68f459c2cc534586560c7c0da822aa49b095c12d80772499480e1a7920305814d0e2b08162a683023c0b14439885610e42a5484186220c3c42040e381c63f2a222d0ed0f8211128e7c047239d4cfe01a85ed24ad44f602d913ca67b047408f8b20a47f17dc91f533b8eba16a43b44491892207327c0c3e71f0120de2ef83e7106d224e02b8892a30b00d42f69184a6371a1405451f38bda47ca519c0f701ea28ca87dc5df23110fae1f5931a90f743ec3ac477d8efa21ea99cc037014d4cde2c4817aa66b15841a68758a6671bf4998d0a106fd4cbe2b08758a65b421c51c47e38f6222b43ac42799f3e1f8c13c532b85aa2f0a589cb1301762ce298bc5f9007a0ff498b4a8d87de36aa0c8c15302aa064252fc2290d29295e9958a5f14ae099c5464a5f84c609ac52f532b94e629441388a6aa65317bc34985c50c994bce02292f2a64f1f044348634a64b173434b53238da2188c88953218c4a1ad298fc65323454c760d081a303f94c6e2fc9316a633182431c531788660eda989c5ef26254c562e28696a6271b6c32653118d8618d2987c3df0b611f8e3e087e2a61b054c0aa818ca6170d8c1bf444b8896215a984c09502c54c1e338867d0bad4c162fc85f709714c0e2a990c70eb14c063a786570a954bfe2aa9212a5fb04a40978026a5f71184340857108e614541d2863f097216748b952f98af61d240a785550ef14bde27d84ff08e6148297ac4730a2a12ea979c2bd04b94bc6105825aa5df0e441ca8440a5db1c5438d85d6a5cf080405d92e6a5d715dc2bd8ca6a5d3171c2dd8724a5cf0994972c36f0d5a42aa971c55525a94b862bc855525aa43ae87585988f3b1e7442c52df82e2210c090463f8c7e4b761e7840aa5b717f4421924325b302840b852d78a8214f427c47b38f66165a969c28125a54b561a4808d02c54b4e0e98258a5a316ec2e286970dd14b3e32a8416a59b11c42828498a5971d7c2a552c7867a098c96352c980ca13fa12ec5ff0389096612e832704b14b1e1008222a58b1a0422052c388e220fa960c1d305e54afe0e9808304ad4af61388667255109063568240a5770804132888aa54711ec07648a7a546229a95cc6a5256f0dc42c487648fbf09043ef8458a4ab03bc92a519f8692467c38487b1115a1d6a95ac55d0eb14ace37b847ea0b71be482d511981624462958c7db04814abe2ff85fb07b91d6e335855d0eb521562ae8854a55b1c2487052ab881e108a954c365254f1a8c2c28880a54b1a6c3b252a3906612623bdc1dd23a116e63bd85b8a54319fc33985d6a53f0d943b1525d8b0a497241cc3470e121d5a26ac83909a94a760da828d057d4a5e2c3837124b94a460da82bea51f1a943b2528d85160b0a945c53d088d4a1e2fc9242a5071cac08a82f283b307641765281a1661d6293ec541088d46f68de8762a1c30d1c87087568fdf1fbc3db527b8bfa0eda93bd0990ec9499623b80eca4bb1a8c3b2525b836a0b0292cc47309ed495637f82c2a4a7103c22c525181de0b12926c063004d490615c8698910322043b2523d86e21d8c919d09b02f548b64158452a4531ab43b2521f8e663462909c0f302c1438687082a6a41f1d944158458a4070cac1155201864e08aa250c4a10a9547de3998762a35f44d4210519f8686155c04a80fb02c91f7e3ef882ca26b20843d64839907222e2899c62922891fe63fc88aaa24b105c2a551119152)) (q (ReplayFast.packedGroup 6 0x1cac27c54978072042aa3dd45521aa4ad2a22c5bb0e4150de1b5925ca16b1e6c85390b5053e0f62a01c37b21820a929d6c5f10e411c461cb839109711c2e63c8d250e66345a2d9c7110b661c2a0f0c76d06a61d2ca3d819502a615d40c98377219e0784145830503b2474419b94090302049c10590bf004d47761b2925c978b0cf411041e183c21dba3c4d4bb286e02aa33dc789070507860ca81530eda0d4c3a5947b03260ddc8678575178a0a040f0947507ba19ec33786d1275a500c8ee8171020a03fc5089444a3bb054c0b391dca8070ddc0a9832b051a096ca4b80152979477619b82c7041606ec05541e18eda4f44a3d8281032a054c1a9874b03260ddc8678575178a1c5438d8ca9295628441c1935110021e64a018171056207848ee5403832a054c3b683530e9651ec0c98377219e1c6c38a93510eba0a045e2808528064bb49dd807323ea096aa01c28103ae500c12c54c1867a088aa5fc00d021950c60dd9430a97b061485f938aa977005c00680aaa97316241b88178a96f0d4c38e856d07b94cde1b89336a96b15ac2248541098118ee40283df0c7552ce3738120a847508c66353d1a7a232a2a58c37f2142507a2e4c5c90c464eac01354af8416026c7ca52518dfe4942a56c5f70d2d52ae1378ba6a9531a6c12c54a784ae096410590a4a94b1a6c0588258a9471e943db54a18a2a11cc87fc3a521fd5116013938b041651123bdc12d0ef5527e9c1876483c3527408280ff27164bc412c81e1004d52760d281a304ad39f67ea8f7b043a39f23f7c7ef05ad48ce95b83710b1248caa4dc5fd0891526602c91b4a92f0d440a993a704ae075c2eb549583ae096291cc74f2471524e23985150ad60e9425c54918b8a1a42a47d46504b152360968127004d522e1b49392a74f1d349d35489807e0104162513b8ad644ea9f0c57306a24f82a43c6f121b61c7aa42c47b0a9550261a881052811520e19e8380a38b1c748e25481a3021c7aa3fc6ff01de4b32a3ec11f09a951ee5e28bfd174e34949738cfa913f060444f537b86ea0bba0ecc37503b12e26145937a96b72d6c5c48bd0a8f31edc3d28146a8ef07f402e910ea8eb15c4a3a4b8984d209945c454758d020f729edd3db044551ce1b28380843f080410f54718b1e0622a37d0b3070151b685983d884830dbc05d8240a8d715ac22054698b1e04c40c454678c521cf2a32c62b0e794f7e9ef936ea11702348455425a72a0cda9f4c5430a7212ea5e2c76d069e06542ba8bc507ba4d96341876e978b06d43b6834f178a1d74a304bc58ede32a49b282f9060a2f14a1283830ff642649f48bfca8b702ec06b53e9a8b634929b2c1b50eda1a0c1a78283045650449f493650329518e3d4837ea8c3081413e822a8f471e8c0a6545d8ab65172907c585241d517e2ad833f28bb03d40b0545ba45233ea157c32b055e08aaa2cc0f5259907061a781c12855173e2e485cf0d691ade31386b6a7ff1cac08a93fea8af023c0af5455869a4d02a29c34d21694ff61b8858927fa4adaa16c3712859514614582eca87b0214a1e53f3869a15849f9544f8e3e0b02a26c05b0269512e3718fcea8930cac1145447836a50a61a78039006e50a29b8c56f26e1511619b8547224d510e30e873c818f003c063544188fe152a845d08b20e5048e2c18371239e048c9fe543f86da50ba156c2ad066d1ebe45587af26b550f63d79072a8770d3c0e08105057d50e602d813aa85b081412a90df01621a6ca169336a86f004409d543583be095aa19c1fd00ba46fa8f7c05d23dd50c601c82c4a85f1a949d2942da1364ada0ecc12d03b142de1bb90b6838719fc0e1542b813e08a2a14d0c506560afaa13c0a5282150961348bfca8471434685538f8ade4e3aa10c3ef09ed507e2c49176a83b0dcc102834f036a0c140e9822b21be1b3c0fe541b86be0bfc1bf53af81de4eba9a7c0b90b0e4d3aa0cd1a90e19505e19582c6a82b0d043ab5269a4d205729f4c68327d1504e2c28762a82306d4141822ca81f0cfc13483610ab64f2c0b053ed8d0a08b2963d2c7067a1f5c9f6540da7964d02a05d23b268150260dd82bea80f1d741185405867e4d02914c5852451500e05880d6a8030d8c9c95383a70622ea9ffd1f727fb426c0bc53fb8a6a150422453f98f3609bc9f653f7834e4ed29abc36526ad446695b9119266d4fd620e9006a7e71d6486a9072a51714cc94553f18e9e082419b53a58b124e929abc8a1115a4d5c9c153b1814a4ec29f7d3cb21694fb63fe8380a7d71bfc92d5203836a197c37f9202a7d30a0c9a253e786da05ea9f2d0a70eb14f8e0ab828d216d4ede2b0834d27be05829c5c0c5276d1fe642a87f927154f8608292d8a7bf43541ec53dda58e4f6e3ec87aca7b311848f853d7838246e29eac3a525e93a2633580911d114d961a7822526c94b2e11886e1045105be0b780a525954f4e07f8105004d4f4617f8c78a79f42840ba53cd811e208495553cb8f520e029e4c56b272d4f1e8508380a78b0e9409051c586a247129e1d0a102f54f0632f8754a7171574335938aa77f04240ca46b98b761ae29dec3a727314eee1958321066247729dcc32b06420b029dbc0c3004d1df63be803287f711241fd8446a76b0a3401353b38ad60e949b984b88fc70d2c2b087e326dd4ec62b98170a75f1bfc16353ad83aa) (q (ReplayFast.packedGroup 6 0x46ae30c91aaa35346a40d855d3853a40eaae8c2a11e514fbe1a093eeab9f1e6ca295383a7064a7aaa8c57b2aa24a7aae6c5630971572e2a08537097157262c59258a97f15ac25c52cd803252fa3c1c54f0aee1e0c96655c78ad205c2854c5630a2642a29b4c34f036a4da27cdc74f1f3503e614480f8ab8b09c4a4155c3868209c4332928129055706365888510a551f6a3e91ceaa8b551440140738cea01caadfc6870e320f72453c8390e12229aa2bc55f28ad507613f941ca6771b7c99d558d867e5632914c36f24514bfe1a292fea9e70a54a79524da93a49329b0c34926c121ee2a9887aab670d449e993f7058d2efe1b58bbeab070cfcad954ed82ae53b2aa5c35f2a9549de2bd92770b2d2f261b2836106be2f227fdc3930346560a7e4c50717453eb61608843057d3b4e7d68ed31e0608e476d4fad9f923fec7d655bd86961d5aaddc01f021956e61a48162ab6f0c74178558d86925632adac34127c956cea318162ab6317f41dd55afa1aa2152ad6c363269946361b1918ca7cf02dc9f355ab802e003405355a98c5a175aad3c043076d56962878cd0a73b10f49ce43db8b760f6aad1c5410a6e12f2ad0c35307b95546aa888b8a4ef49dc426559f84ca2e42acec57b253d2d86134826f16c1566e2bd836522d556662cd9597a2ce0e0aacac01f002202aaac9c0e5021952260d09488a7af0d3c11593d7045d56462ba83dca90317f4a40558f86ca1682ac6c34d171d4e3e1a8938ea287143c54a471788ee450a147c28f0e2d2e260aa8b88ab171a0ca5b55898af61662ac3c73d09fd561619f8162a91306941154b55868251ca55ed48923852ade1348b5495672af455b826915652af613782651579560e31693069d43086410b8ea0a41717dc9058696ab0317c42fa82c0a68f0e0c2bd9346aaff29b45434b0f86820cf458751bd8e66329216dd1bd05b555f68509482aaf70d94a37508d975a300c556908d160155e65328a7704c62a4a157c34f055d55de1a992ed07b94d262bd9348aaeb15c42205441851a5102992c5bf26495106197828f288155ce1a893f705860b040d093d2aae315cc220556faada231c13188c2aadb09bc134893ea2870a348a1556b8b86174434b53158b764c52982c36307011f561e393048e2f1c5c3ea55698a0e143c660530589760af425c44a9a60a1a5a250c4a90941559e2fc86e8a7eb4fd480b5565991a2e349848adaa73b17e49ce5563a3020b0aab0c325063a0b1aaafc28d058d557601c82c6aab715f43d98178a7870d8c9e1555982fa03b2588c5fd0e3d29065208b10aaaf0cac19082c6997f142c2878cbeaaab16440ca406380c2018ca284a6d94da098c52c5553867a0d044ad4c8f8aa6154464753b586a2054c86793b5066d55464118598aa9f42cc1c14b1196122c441328a469f9308ec11b8fc89ff708f47fd554d8b8e16ec38f544f8342069ca27546f868251bca0a544f8baa170ca27554b85fe4c0a520ca41160a09a451f4a4184c609bc52055499d0a08747c155478a163282aa2c8230b35550e283850b1a0d550619e834114c554fe28783e8aa7b141c652539b802e4e6aa80d3090f52520a997c34d0f36429c839932f010a5402a9dc55f2425547e37f951eaa7317fc39040c780b2031c03855378bf60712a15c1b7285554862b784ba85cf0b9ca9051b9806e46e2a67c00f299d548607386f9052d528e2c280bb2a414ec61aa93b082eb051ca518174a6bf15bc1aa809f26bd4436033910ca74b0dbc9d25535a22a494aa99c58f240951e684f934c854f0dac2c4811b28f205e2101c33b054d02261018089044521960228228854703bc0d482a28337066c43281caaa630d043ac552fa9aa1bc4a22552d88f2152a8c9c629232554ae01d9182aa5303dc96654df8b76537aa93c20106860c6aa92c68526fd548e2028302aa431ab492944e18b8e1382a8fc0ef054d488e0079222aa3b027c0b8551ba14e4ad29ffc37303a60dc42c491d127fe0bbaa8cc3012752484aa05d40b2725545e34d94f4aa2b0d5c19b551381d2152aa88c1b9045954162b584492a0a111aa87c5fd0e49543611486530bf61a3aa85c07f082d542600f80190195541e17d837aaa0b0e9423555038ad6152c21684c0aa03197c11654ff8dea1c82a3dc34d28f553f601f810aa9f71bec23d8296a9f303bc15154b186e252c2a7bc27d03a60dcca1654f584fa074c1b990dea93f0d94a4f54f388fa138aa78c30703f953be13a9094a9db1d3414a8336a9d7172c2e886b4a9d3007c00880a8a233427c84c9118a1c31c242ac80f721c1539e141876ea9cb09a4a06c33f2819500e14482fb2805538e07d90d51071538618094632425537e2de86bea9bb06dc051822c81f3047c07c54db85220bc2a6cc35f06ca31eaa6bd09f21324cdc95b80b129ad0b6616c81fca9af1a6c12f54d58de21cf2a69c55f2555531e37f94c6a9a31a9c22c54cf801a032aa34c37528d1533637892e90e79532e0e98f92a993439c19591d0a16b0d3485a477f86be4b6a16cc03b04b9020e0e98083258205f487342d7838e0b5a07cc36b0e660b648e740f181e203e43bf53cda79a22a2a63c1a905494f1623093c4a98b43fc2a09178a98711ac01540fb868a156c07d8160a55b158407d92aca97b1ff4a5d54ab88e652aaa5dc35f06fd44661b89118a957) (ReplayFast.packedGroup 6 0x73c8fd81cd086a37dc6fd823507d503760f3832f065207cc01982ed03e2066c003918700761d346c380dd2bca37148f4805510c237241e58dd3098a1d1431187291aaa01646e3840500e1037601981e71b0e07cc6e0803b01ba017c1fb807081bb050c6e4403383ce07c40f9819b000e0f3443490ed01ba181430680332bc903760f381f103e6066c00388050e9a0af406e8f79039a491c11a82cb066a10cc31487d389e61d12219d187100a10d492382cb039a08d47bc85470e9a14fc29c854308661d1431188871ac910ce26283cb110e357219ac2cb03e60cd44438d58866b066c40291b1110e35aa06ec2bd03ce07c40f9819b000e461c06e8dc50796131421983350e9e0ccc1948623112e1afa219c72922aa355219ac1e71b8a066c8c38dd3244a3724a9584051b8d03760f381f31b8207c40cd8007079a21a4876803b06520cbc19a82ef006610cc6b880dd1b860fbc84084e5028a372206ec3a101ba3722219c05b227a0f3c0384033865e0ca40f381f3066a0bbc1c9803b0e9e1d3429c854303420e7c2eb8dc30bfe06f46e880331ae244f407084e523750cd63e983d6857b079c0f881f30336001c1e6886921da20143a785470e9a0cd429f85390342000415e8433072618a424384f323260e7c3a285ff059621f46e48dc32412374243ecf79039608d443e8d611ab648246b44433857a00040f381f103e6066c00383cd10d243b4402874f0866015c5ee8c5318b608e41f58e2098b7072c165888698a70ccc3a68329046a095c0e5862305960e7c3a28dff09ce177c92b8e1b0902201c9048d792252388a219c1e703e60af400081f10336001c1e6886921da0ccc194843304ae188c1cf8dc321f6188c1cf8dc31b8a01446aa805b0e9e1d340d0817d236a032435a8d3500464d4420e85fb1b9910ce6e280512262355215ec1e703e207cc0cd8007100a0af42198bdd1b8a01446aa4bdd9ef2015c6ae4433865e0ca42194bc39bda015c6e042bd857a2f06197832903ce07cc219c2ef0f910af615e81e703e207cc0cd8007100a00ec2198f791ad60b3c6ac44339b8e0fcc8c142bd865e0ca40f381f305de07c40cd8007100a1d3c19982bd04aa2f045e18f79047210cc6b34bc38e9e355411d84331b9d2f060e587d317810af6197832903ce07cc17781f10336201419982bd0396221c12b8dab0fa70fcc6e344338c4a1afa15ec235065e0ca40f381f305de221a003c80506520cbc6df8dd70c1a45d46c4843310d243b43e982ef1bd20b3c8d8880b0396013c6ed8d5701ba377c0038dd907de2a3462d8de50d5a314a003c00100760e8400392091ae612046f382bd238d1f4e4028dd722ea36248c387d31bb60f5c1f98ddc8fa7375c8ba8d892052202c8d582350596131490a8de5112645546ab419b83e2079c0fa8867033637846df84338c1a18e490b85df1bc6376498b8ddc8337219c40481f303ce07d401d83cd1be6372c0cd8e1d0866499c4318e351b2a38ac2029182886707d40f381f103e6219c1e68dcb1012066c70e861900ae391421981cd0fa620548d584c517ba188c5e14bdd9b96186402b81cd0fa620548d58df306660ca419782571c82224c6b18e2b019a05f41768d9509920b3471a840517812f0e3a6873a912f455412a48958b761cea219c1f51c8a079c6e5874f046a08e472083eb8c461afa1cfc74f0e9a06841c886010bad066e0fa81e71b9607cc0f8874f0666151c19a853f065214e42a181a107260fac706819b1c8a464c24385d90bfe06e471a84b91c86122c904839d005e10646a48e2b23ea0fcc12a8d63046e2f720cdc1f503ce07c40f983eb1c1a0e241c98dcb1be61d3c3a68329065e06843958617059e0bbc21985d70bb217ec2ff8e3f1c861bb40cd8e41073e16c611a86be873f372c167861700be072c3e88849073e1cd20cdc2390ca2066a219cdcb059e0ccc194862504ae390411c8bc1079e0fdc5e18e35099605146ca913d1af90fae1c98dcb1be61d3c19985470e9a0cd429f83290a720cbc0d0860107de464c2eb8e4505de189416782571c8208e45e043cd80761d3c3a681a108660e4c2d886010bae181431283cd22b2391c1f58e2e8b630e4c3a7874d034216c42eb86050c4a456c8ac8e108b6317ec2ff85b10c1a37346e886c91ce516c61e691371c9110ceaf384332bca16c411a8def2bb644dc1e688951c3e37fc71190051c364cec70b4895a26e0f343a6805720521f4c40a91ab098a22547078e131ca2225c8ca8e149ca31d3c36086b51c0a188c99d8e1524ce382a44ac057226e0f342ef8f49200a22543608dad009638f4719933b1ca137beaf2874b1bd63d243608def2bd316bc3b455e58c1618346e245b18b621b0435d55db9b8a576c6e1443380761d3c3a681a1072218042eb86050c4610cc1e68dcd262e371a219c4332bca0f34af492672bd7387c98b8e16abd3012c98b8e32abcb37ec98c85db2bc910ce1e691372bc610048ff83b71c9210cc71855e7abce456471055e78c1645646e783cd226e391c72795e71c224c5c71755e7a00a38e499d8e2eabcb37d498b8deeabc738dc98b8e288e53461c4028f791b9e1ca46e255e18bbe177470955df80ae124273ac2191ce95776331887aabb7177c1f191e0abb3122c2f4870c8923183424855d78a9e4d52aeac6a50b4106ce016829d0365))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc10e8e808f033f941f38fd88efb0f8c7ee4771842e3a9a34fd26b092d1986405831ba13a02fa011c31b0045168e1a781b5282e43121e2cd9128a50e4e145834f25210c6e1ef8014833f56bc984401d84ea0e0a00ac01d002a01c20cec19d033e0c6a05ac27f10b9021e13591488047021c50885ad0b4e00540ad8023138235ac0548771016a36246b387b507260f1446887810b4642fc2c689db138e248c2d8c0b9266d168e2d78e26878b1dc420e83878f5e4cd205ac01502b6008c4e08d6b015202d44e588d9070e023c2328d411a86169485f4393872a0e5c6a285a31d390e1e46c947b13f103c61c9839108ca192c20540b5938202d428c8d70816b2844043c5611b36372c4ea877113820e1c1c8884d109e20943cd90a71b12514c83983d9266a03bc04285b10dfe197c404880f296a048445e846113f223644f0936b0cc2021c2bc894d016a1c0c9b48980816b17a43be877501e21a7c05a83c508b5372e3b88dcb109e1e6c8539073083a4cd26e5c5611b35372604791ae8ee337242b08a111b9602143b88dc9142237342b0839113aa27bc09085790cbe166487493349b9b023c47447718ee2372450885611b9741cc3cd884f1b37366c2cc477191d2023c6e489c10ea2275423087709b9316bc1c88e051c0636fa6b5c45f1ad537163d58833092d370e1b2837e9ad715946b54dbf8b4a169c85f4d9b8af227ba505c5071415365e28589fe9b23435499a4d898f36429ca29849307b135c61c883970ac635c425d8d878dfe03bc9db4d7187220e5cae64d6b872a0e4497784430cbe35a604293f29acf122c24693b69ac73ff42678f549ac318247c04d5b859e08e40e54d578bd600d48d495d89aab178431b4d3f869619942a987589a6b00f485745b18bca16c2666c4bb24f612f265cc03524ad31d68f48d8a98b71b9caf44c53869a431c99a4be580ae48925f0c5ad0e852f763a5876a8fa3481c3e8489b913648225e1c74f06660ca435a86bb0c4e095236cc6270d7d16c601785b0889b113441f42458db2091235bc74d0c560b8439e42458e9e091435b4bc197821a9c3568ccc978332f43528cb8912f381471483e11c2d1f463a786250fa21b6435a48918e9e1d341c995a8910f139c44342eb8e9a18ac1758744910f1d34315873a90fb1d34a3348618b561482424ce2f1c2e36ac6af47d380ca032a3e8c74f06660ca43128dab04aa1afa3c0c5af1c511ca678791aa8c030e4c8c945fb97ca1a8c5f045b1883a46220e6c5db2621066e16782d51b1503766e08d8b1bda218c6fd40338e9a510a003c1e703e207cc00383df006603740cd9133039912b60278780886f16c471441cd839a0cbc19482ed0a7e150c1cfc4f70e7d0cd66f883e51bd907361ef8487066a0e7c26e84ad039a37b43e98d8e839b121c19a84ad23fe0734311832f06520bb439f90a9086e375c6b9813f1b1110deaf2874b086e201443386350d821da221bc5fb086e361c09f8d708bf737046fb8bc3086910de02b87231b1210d46cb4335865e0ca4176833507c636346e18deb059a37646e183330e9a0ca445782571c2208e45e34335abca0cbc19482ed1bda376c6e28d8f1bfe45d42ef880510ce18d43a686c7115e38820cdc0dd0066001c1ef81f303e2079c3a7853f0e96150c0cd95e509fe0cd430083cd0e521f446f68ddb1b8a363c6ff91750bbe1f3440290ed10ce18d436086c91c3e16a42fd868f086e106469f802f0746120428d47d187be0f8c6c68dc31bd645d416684cf0b561f4409f851b109235dc39a84af0dda384a394ce2507c63852300c53f0a8613fc01d8323065e180426e83b723fe120425682c3038a4ec43948dfb1b3604fc6c1472986460cbc161832905da1ca46e08d8b1bda35d416a84cf181203cc5694729abca1ca46c38dc51ae2374416884cf053e3022394c2cf0e5236646b68d8f0bba0a7c376889110151ca68ba87d110921ca426787d3827e35e2394c2cf0e9604fc63a8c090e6a1c0c6c043358a7e150c27f95e5065e0ca417682bd066a386c6f68dc51b1e389416684cb18e516c61f38e0488670bfc65643cd9c2e0f8c702433587ca37246ef8df11c7a578c02b91b10bb61b248fc42bd857a0f8c1f28e0a857b386c1f38dfe839b176c2ee95e11c62072698b8e488067001c01981f503ce372c0f98df31b2a0b34194833303e200ec00383df065e0bb494282551bc2358c11b8bc68337001c02f83df20fd0376003803387be54aa003c1f5000e00cc06e8e1c8067001c0fa819b100a07cc6f981e71b9607c46f080331b2a461c02b86192052202c8d58435235a08d41658335098a485472040dd800e07d40cd880503e637cc0f38dcb03e237840198d950e9a03746b18237009e46b40e491b10c0a0b2c3e98e4481bb07d40f381f103e6001c6f0819b100a37cc6e580331b2a45745e040338e9e014c0e782cd086a18140e485b11c81001e0cd9187100a07cc0f881e70e9e0ca4197800700660bb406e860d1ef20af40e6874d0a7e150c6c58d5100b20f346cd84331b1e13dc02b8745086a188c6cb44338c5236441f982c8879b364c29f85430e560b3c93384f90396363c11c91971b2d0af67bc860d057a362c6a883cd1b360b3c40581cb1b1e08e41fb8dab1b2d0f362438d8f00ae40a48d58435046a131490a8d96857b18343a781cd80a6) (ReplayFast.packedGroup 6 0x16bc44b85fb138237da1bec53f06520cbc2a1803703de01c402f805b00b20bb40c4837d09ee00cc93083c986520cbc176800707921adc6c58d85053635b235bc0070d6e050c6bd829b1b651e360038dbd0536360a35bc333065209546fd8d591be2375c6e084cb046e4caa1e4c007065e0c8c15f832905da0f246fd8df11b82362c26582d518110f261e4813f028635ea1e4cd6d028a364a1bec53f244216b401992f6835700140038323065e37cc1be81fd00ba1adc3c682bf24da35f40038db51bc20ccc2a383230a7e14e43a585431a9208a4890821703562dcc5ba8ab50f8a051409f80f50ac2223471a8d950b5a221c5b68e450af6165c42790a707b217ac1e4478d800e41ec0fe46b7800e07f402e8db51be60a6c1818d7c86fb1d2c62d8e2a800b0df400243cd800e36cc10c83cc8923016c93643cdabc60af21bec5af0e85072e8c8837c800b00140e54277847a013c24841cb83ee377204bd5270ff900160fd874f0e9609841e685e5007a1adc32f85f90eee397c34884190d821b440f68d4304c20ccc1948257000e28ac0158e2b05f21d2c6e38f9f0f8646843c687bf100a181c10b802d047210d45af81cb04ee00141af8c53012d28ae0038e411b72373c50dc5e11f3e18349934a118ac2560a35bc3cd04c21794199853f0652284402e805b00b2371c0c482551abe08dc35b8b5714a202e45824a11a4560f32424c5390a863e82313c74f0c4e094c35f46b7942238b2319c0070c6628ac6db46338432085c6a545e5800e0ccc19182290eee280a1e6c1fb1c56179413080070e9e1d2c0158e050bda1adc71786070d8e21241e6921b0c6621a420c86970bee286c71843cd84c2001c01586b71c5e1b1c3038e05079a017c52f8f9f24da350a52fc007005617b49934849800e00ac702803504c20ccc19182130452215c3e088692436282c1e646b78da21adc00383330a8e0c8c29c874b0886297a35bd26d00b22f0a2f2c26103f6001c1998323045617946d28e0f04322e4c7068be1086d179671688490bca18243068e330d6e371a424c1fb1c5517962f285390a8e1104003833304c20c8c11586c917820f8c0158a11006a215c3df87c3100a21d4424841d1a8647d46af91ad03da371a424c2611422498c0f68849235a371a5e0c0070056112e36485e5006a08642254a1b9436333a515c21b1a6517ee5e085fb17b528963a6861d0e75286e01a90ed0f8232e438481b09417017c936427981a209e24ffc03d230526ce1808dee931f11cc28984b8926705c425d84bd008617f421683b6921b4e3485093a48e230054117822b00ee44122e9d30d1b5d17061958321057d09e610b82788b734e74a8783dc89a3417c74e841d20691136914909b0df906660cc85ed006a16e200ec2f900390e5e1379482804716043a484710a9e164c4269099106a1d8c3b084d1062e113200ac0151fce24340118501072e1c446cb4397804614042e08d9702120e5a2e0c9b3004617042e98a0b0e423f746b3858f1e92263c499909f06761fec98549ef8b221db24cdc5910edd25be13a9598804726cc0118a2a92b31e2c6a048e986ca15ec2a98e1480473f9c48688e902a6008c512874b06b235c44ff854f26aa213442c90990f16401419d833d131e256450d9083133636bc4b7922913dd286e130827504d2286c4b781b51b3540164748023144a35c44ff854f26aa21643c5874b1fce24340a983650af645a41bf826904de3f7417f896f12b236bc4cd402386ca15ec011855306824d548b4885904d209bc3c5896f12b23504a7a899a9ae33f9c48683651ae23f744c7833b2a8a0dfa7f7c55526aa459c7f24fe78b22441a6b8c1091ae136fe19d8dbe9fcb0cfc6e14fdd93660c044c742db85120b6a7ecc36f2ba93d264f788e9145616c44994ea786e24d32740c5530b3139ce10e82171fdd39462078e2786de1ab405d920e9147228c3ac4a11800e00ac10c8ddc94070ccc71349d59c5e11446af49cb8ab211c407b88a687230c8c19980070451008e0118015942216b400a402380461a6c1c845cfa73e56b21cad015200e0f8c806439193aa26cc51585512b1d05861b585a08047173c1ca83910046394436895708047173c01186d51395008e34d83950722008c2bd8e51121a15542d085990612213c3cd816302c20214221856b1405394636a85ce8c67177c01a86329c8f1d948488b549c870d8cae245958af2165271fc361070138f6ae0859a9c4f001c1154a3186124ad248bc3490436058a011ca310046245a388c56f0e2138761a092b49c2b0d048b44e0386760c04a5d4defab5a42849854de986c245b23d1d45d01ea1e8a3d9c5070f6656b26f3c507023a556a6f2c2f924b537668b3837e9ba3192c0384dcd8dc20f724e5c5711395372e0a687a50ffe0dfa6dfc30106fd366e341935c872f0e441cb95209b230d640b84d8986a60b0a6b8c391072e1c742b684c09ad715b425d4d678e96054c2ba90be9ac74d1492d47a98f5205826a0c3412835280e01180f5140527e61b2934893c3494c41287a693b704540c489c781620352078d15f0b25005600a80f1138d272e1ca83912589271e3b5874b261a36fa4e0d04b20c241dc9338fc293033f0c2288ed0929b0cfc84a4923a01e132c7ae48d98b5e102a468c58b09e922f66b18fe2901f162c27b47af9fce)) (q (ReplayFast.packedGroup 6 0x9a0d5d11d0b8a105a0cdc05f0f4104962a9857b1145045e0be80c6800b2f8400240678ab2229a019c03d076900160cd92070336049400285430a8e001c29f85391b4e00cc0e480670e5613d46604067833600142a180070a7e1d3444e8dbc8067001c26284c7099236f41758d84800b005400280330336045c0e481a3000e1d3c3a683230a7e0cbc2a185e100ce17f442185d7057e1814315863909ea21a43e081ab1842306c0d881db006230143998d828357005401985e1000a066c0e4874d0e9e068c08b80670bfa175c302863910da20f4433918710d21f043a58007065e0c8c42182bf0e4e12042a1853f0c5613d437f8125035606bc91284c70002331466182330a22215c0eb85532b7a2f7c4509099245106be6f6829b1af106ae3c68dfa80cf005401985e1000a066c09281170392068c0e380070e9e1d34191853f065e150c16080670bf2175c302862b0c7213d44338cc119a2307c8c3858103b606ac8f48c57098e0dac16d4067800e0cbc1918005058207240338df51c920a7460f4067800e0cbc1918005058200cc2f0819b024a045c0e481cd0356091c30591e1008e21a443387c1230e06bc8f480671a7a362c0f5c0e1245d019e14e80671b310736003832f0646001416081c9183d049608b81c9033600cc00280070a8e14fc29c85431b6637c42f082451c36478443487c122fe35ec4218e3b05de02fc0d6802d1a8a07ac3bb8ddf043238da08bc1c9033600cc00281251c16481c0038db30bc21d343a58e1b1b62478414c82ef10d243b43e08cb9022e461424087270bee38dc10c86670cd6377c0e68e28824b07240cd8033000a091415e85e1024a37ac6ff860b23c221a443387c1230e45fc8f48d771b1a00e4033c06700e104960928ded0c1617848f083a110d2219c6ba82cd230e31d20e6c6e7199504962f0874d0a7e150c0e6812510d24c6444e8e24824b04946bc82cd0286363a0e6c05d024a41f42f0874d0a721d2c2a18db123c20a6443490ed197212041818d8106fa1c9c0f585f703990b36070803908890af600385470a7e14e42a18da51b4e182c00383a120f635ba122d207033507366bf8d731b06182422541c9833600cc22180050066066c0e486ff000e177415e8db305de481c70d860b2bc638a416687c110d218d40e686c91c7209146ef42cd800e36cc0d683cd073d0af60e486ff000e0cbc19182c10bba0f949038da905e2385c98b8e1f057a388430381cd10d21f040d6821903d6376a15ec0071b52091436a8ddb0bca08643648b6e8393068c0e48df1066a37e41f388910bfa37aa0e4c1a3059a0f941f384370bf6072431888912bd60af2318c5fd0bee383a0e4ce310392384a21bc3e707ca068c3188891086e17f471887d11c9d10de21b87d11c2118c600a874f0e9a0af47118e210bfa468a2fdc2cd07ca001c3039207057a388c6d488431af2073489c917e859b38ec1668443a40e0af21cfc1eb1bbd0b3600a80071b6617840d1874f0e9a17f442191a30bae35ecaf18e390c0a45fc361932684ef1e2ca0d419b800e2f7422186e700562f7422186e704ee0014019839f00b20c0c3b98dc70c1a1b042f08d5510d21f0429c85470dce1b842238007065e0c8c15f8283033600a40d883c9048d066e29c85430a7e151c8908007065e0c8c15f83290e9621248c184bb0f960bb435b81b10336091c1be82cd1bf509de002803317ba110c1cf86d70dce1b843608dc7000e17ec6dc8db71aa6176c13b45fb8c1a355443488670f8220142fd8d5922fe45d46a792951aa117ee2f082771c5d0e7e3738437007a4a143738437007a460c1408dc706520cbc176839f1c66066c6af8a81178e02ec6334443800a001c019863103f90e7e29f854310fa0e7a1e4c74d0a721d2c2a187210d3217f425d437d8d32474c25d42f185de0f940d542ef9be20a7471d41ab9c460a746f64033835600cc3728bdc85a30bfca584247800e091c6d18dbb053e35ba123d19b053a0a846ba418f8bde17ea06ec0070c66368469b821d1bc500ce0d581ef0e9600cc369876a8067063c2d780dd000a2f84019832f06520bbc512812b02620f5c30e805b06660c8c003837d04521d3c2a385390e96095c89882470b8617ec22387e5112e247c4e18961089a26ea123c0150666151c8938323000e08a43a7874d004e175c01e85ef112e37743198b92831f005406e800517c200cc197832905de0f5c30e837d0e9e151c3a685390e961da436d86e3088e1f9444b89bd0c8e175a019c05b0a7e150c019824709ea04ec008807081bb001429f8329065e150c06e922103de0bb4019923509fd0376002853f06520cbc2a180dd00662894176920709ed03760f785430a7e13e445283330646001c002837d04521d2c0c7805900e200e401e80dd0dc657a206ec5430a7212ec29f85472242001c1978323057e0ca4178874b0886225c35b80dd059a3d2c6ce42cd87920b341688dd28d6f30145688b7718a231548cf8c588793364c6b681251b19063e194853f0312150c27c800507920ccc19482550646001c002837d045200e40c780708bf71b6c348418f8036006401c88a50e9e151c3a685390e96150c0c78111002a4eb425c85f30fca175c32086910ed216bc223418f802a0014003874f0e9a0c8c3a5832f05825604421871f0bae11b40848641031e) (q (ReplayFast.packedGroup 6 0x1e820cbc96524a21e8209bc909067e172c0cb85d50e7627ec5138365117e28845038581026e1b0c3b98fe518a625943fd85e321321d9494f86510e5e1cb49c8413783460be409b82f296af158432988ec93f7242451389971fca1fec84c89fa932f0bfc4cb49fb940e473c4cb49518ff6427c84c895093cf0d049c28756937b2f0c18990e092ff154ca0a4965a8da0dfa361c33f0d85254699b94a5256d243e0c788e4920342544f5475b81de42a2394c23d04763eaa0c7c3f905f21ca44de89af0eb6063a431c08d02b91d6e0778955132e0cf43bf87fd0ffe200c3cd87a51046218c480818b0eb6289a480c997125e046c0a3486396ae0574484475b83c24efc2bd89fb0d23142c2fb418f935e0fe44de872905f2069c0d0818f0d220d4c163871d12aa265c4fd877f0ffa1ffc401879b0f4a208ca2f89090eb6062c0f095d7144d1d6e4cb892f0236052a38fd56f11860ddc3b381928d2328841fc82f90e5226f44d781a7034225544cb877f0ff61ff484f879b214e4dbc4848351058e1bfca0a85230aa645dc506818b125d063e4d783f9137a0be42e185d5034e06840c7875b12aa1a4413783830ffa1e6c3b3871f058e0d44431935912111a461fc89bd031e255417c930d0e5226bc3ad85d10b96068c00d81a70342008446183830ffa1e6c348874b06a60b1c86785af0eba1ad4480818b019209641bc49018ba2172c35a88c307f206341bb89e703f64702348c8c30ba2170c00985d5034e0684010871f0d220b1c1a880a712fe2544247886392024dbc50047af86a2571a3adc5c30baa069c0d08195032607841a882c70e3e2ddc2ba837702e255bc04289eb07062004401879910460e1448f854f12c9063e28089af137a4c3400981a7034200840c78195032607841a8856f271e0b1c05586ff0e3a1d6cab480050b1e11cc21d84ba8eb714041d293e925ea433c7e48a2106ba09bc3a0c55328dd063e28089af137a004c0d381a10042063c16384bf06a20d4c4aa8a21014e09bc3a083a52ad63a244e847418026006c038418f8026006c03889bd0e3a0fe415a86ff0ac614044d78729261a0be42e885cb002600845b6895504de1d042a085430946433c1ae92db0ffa429c3ad80a70156117cab8818f27311d6e9c78a2b13a24d843ad890e8e8326bc1378729004a26f400d813b0b9617543a083df0e3a068c00981a1004212ec87f83ef015655ac3d789d1012239e473488631d192db62b185cb0baa4bd41f7873d02d526f6394830707f1250607d935912811ca639489ae92ff32e480149519e1a396c10e8f2491eb23d462a897e8f9f06545bb876c8e530fe418282f912aa0cf413787cf0e521cac4a8892f06c64b6c3fd892f06c6427c9c989ea92a3068c0d281a706ea062c5bb82f7141a28840be81310aa6439c5038de912d51ca6513836525b61fec84c959d141a062c39447cf9316004c0128021014e2d5c484810b01e6396a394d09f125e4e945b6896a87f326bc3e7931d034606844a882ff137a192c204840307f2101c4618fe11f56202c39487cd00563fac7ed90ed0a0a4cfa4a8d31d0026006c038864b080e230c7e747cf8026006c3e748e18aea3642461ccc512a2230c13888e0998b23344d682731289330e4a282ff1285279e4f388e0998311849cb4cb99972087410d8f8a997339dc10c8e8a98b7316c4c54c759f223f5410b8e9098b71c244fd4c598d1a0d5ca444c5581e6240209bc1a3003600940d3813726f604ea5edd2292122463a49ccbdb12713146347948892a309bc13a895093cf254450f89e725ce25a2610cf171e32122c7894c1ba65e52f2602c36306ca24e25f0c28921c12f7e14492ac933b16241b183010676068c0d28dbf296227043fd899d12e20dcca6b4bdd86ca2f0e5e1883891eb03d407b88f491f723c404888fa97b723b49c989f2868b0d14a704bc3915a1e2c6df4bc184fe366a5bbc1530e960d648674b738b1227025b6c37303460694a6b4b5fa7860e0a5abc909011a2552582c1d322990bc612d82f104a92b4612d949d07992ad60038333140608a4368839e94bf005c00680a894a34cc40bc4a2b8ac60e9487a85190a8212ea512c55f011e560a4f0c68d26fd270e3a385590ef127061b18269278e4f9a4ddc9e1268125861b1833f116622e445d879b0f761e2c0b1933701a20e02039c20d00e5247e134945a914f19ac42448a5a1421bf2451c79d01b122762838596912f15dc2fb489188f604a427c4887803e006400a486d8a0e351a42bd4390022460a424c34125020e0241ec33f011a4fe4adc410786b215d408392d88fa30d946df47cb8cbe52da3d0c33f0f523f923c6c0ef2b9d1dce1b2876986761584a7047278f36429ca2990bd0ead1b0ea31945c8d6f104c065465384de4ea496a463981e60c049d4815c8c67019488f46318ca618940d745fba30212c439345f78a9e165a0b5c58b02d517963078d5a8bbb010c9ce83bb0bfa0f722ebc65500f6105a00ac0152ae514fe00a95b28a730054abb444b802a4fda222c0152769110e00a93d2886f0054a4643cd802a4e2a1dac01527750e7e00a924c866b00549a942f1802a4c7a177c01525410bae00a935085b7005497e42cd802a4bea15ec015260d091e00a92ec848b00548814233802a46ca0e6c0152345072600a9172835f00542eb4027802a) (ReplayFast.packedGroup 6 0x2306841811b279d006e141801a8f1b029434289828037006c01282610f1a23ac46688c1118e45243fd909f12d11e3600d80250f1a25144ad891912b91e3600d802512d61e344da8935145a554c5b9478d8f1a30149c687fb213e24e4973890d1249006e00d88cd128a257c3c6c9b725ce268a00dc01b004a172c4b3894f11ba27949738a128b97062c09b401b850a1b9c370802504c2006c0d080210196172c3c688eb12e2256c4f880bb1caa3be410e802a8f1b23944f58553004a554c130857922d60d8449f92e1132a24222e5d553010a1e341c087fb100242643cc89970b96231c469922911d9172e3c68553070220043cc959b0b95265e475897128b627c248cc93f121a24624cac0252aa609840c58a0d0aa627ac2bc878d22d5263e2a9838492e7426484f858912e605e24c5c6630aba0d944244983834a06841aa823092e74a0c8fb49698dfa234a4b1c4730a2613e24aac58b295525461bb83f8929706e4a30494986820b4203ac03b03f9002e02680750015250e3ae923e92830a44951492f84fe4332495c45f28d5127e1ac9590886310c4212849f0a9504ee008800d027524861a582712a9e1d620cbc19725fd247e7398e82923b05cc8e448c38676230a416c2631059246e2b58cc092270cec4d9490182aa42da07cc2fd01f106ce2f581b282d7144c0b548918b1e2242443c011110d23f62b1898e83d700fc0f548fb8ae256fa1dac3270769175e21785d691ef0c8c50148f58cf24e1a479c3f31f3923c60038da0866b070c19a45c98c5617220b7c15302dd230e1af94028f134e6c3c4482d86c24b1a196c32d28810ed619983b489c70a4c27147ff86c60e5a3efc2052a491c861b085230a4e11643ef882d061a4df22eacdd90b2d004e00989af12d609a447243f98e9654520d1c08f27e5004e4d785d50346004c012890906aa0be418081a70342262ca278109057d004e0d182f9002606940d0802104c2056c1fc8721069e425c62a822926361ffa390c30113150fe60d083f8834706840d1815b0e420fe61ab8bc107f11c860d1815b026e06520d1c5d10b86068c0d281a104c200944848355291208a4052868f0e421b4412b472184c200944848355291206940d08229014a197c1b9837711861c841a08a20918724d4490891d1a821574ada87fc804b0094472486da65e3d123ffc8eb04ea28723e7c36518a51c860d1930b0d7a1ff44eb8a2d214e1c7e2ae95308d7b254498545d584c2243a169c55f2b050ad613586bd2571064617d82890405063e2bd90ea830f0d5c5e04025830e00941ab868305065222012c013004200940538b77031e021415a82d306ea06444cb838310021e644f5891f12d5172e4f9891f12e50ad60098021004a029c5bb82b52531063e130818e804b00940c3c2b50edd009615a8a0d056a1f3c16980250d02061c18e835d06ee51d439088e1031e12dca594191856a26ac4a289b71346230c9738b7706ee257a0c3c9af004a1a042b8886d2b420ad40f081a50e9606440d38353066e0d7416983770e422384077818702fe17542e58b890e7a1c7c4cb818f07061b9c3ff844702421e942a091ff09f2550c0a647218e4215ec461956d11ea23c447e92e711e523d62aa833f22d521b615a85c30baa1c941ee833906b221b44d588c391ee251497089a290db21b4506872106ca0e043fe879b12124b8c4a0894a8e43257448992e113e50b4e15a8192812f0d642ba8dcc804b063c15a81a3002600940fb872113a2230c0f0894f1306042c0488b7706ba26ac0c9830106ea05fc1bb8e6b1cf634ec69c92db132a259c16980969187098415a85511186036c3cc880110a6065413082b516ee0d740c9837511ea520cac489b691eb251484189429187154413082b5118602445bb8193128a0dd4661934712b91c864708195056b1d9c4d7872116ee23d450b837706e6265c1ae827507061fec84f909912720ad44f548f58e422ddc47a837506ba23ec5138a17285e24ba47dc91b12e625a4067896291eb1c845bb818b06f1230e4a488fa917f0d4c5c4486d84de25523c6c36506c225ca1fcc013004209841fc88c318b202a2390c5af0ece1d2c00981a5034e00840c6815529d61c8405380a906ae316419b826106ba0ddc0c1890913d61e3419f83810ff642645b68a1f239a25ca3c6c9ad239a257a390c9af0ece0fe4484833f144e240450b4639867e18e21fcc1a503420984461835704510ad69c991dd12550ace0d381a1069e0afa0cbc79b109e21b209bc13712120acc51082b50e4206841fc819716ad0fe64cb81a30342281c18e9451133e1e3413083f88e43288409b89090b86004c01285d519890ad651081371212170c00980250baa331451082b318aa2422159c2f9026e24242e18013004a17541598721021642a447a8ccb0d862802159c909026e289c17c83651fca1b0c3fe879b1442239417c88bf26de0d3c15982b52152252a4cfc35f06ca3014098899e96af2d5c5d64ccb86ca28b23adc6ff0eb53316390810b215223d265cc55b0f411e362b0833f07021e34a374c5b8ab620f24a4c08d011e252262ac34f140d23d662d88f5276d2c161828b0497871584abd8b550f1b1bfc3fe878d05892db68ee922912d1281e0d381a113f70b046c382be832f0d9419f8561032d22fe1b2833f034e06842b08965275e)))) (q (q (ReplayFast.packedGroup 6 0x15ac37f93b32b96197c6b49178853f15841b2883d029e0d043a3838f071a160441f87a70ff62284a29907316aa0dfc9c687572a620214130829f12da197c4ab885d131903f64718581120a23e448189fd029e056c07e490591c626c400188db0b021d1c1c7838d029e158441f87a7280a514c83989d301de0214a6248e39412238c47c8903029e056c4fe80fd0b0a27b2481c00311b523e600185610ab2240c0c5892891c7000c471856111b5238e4d887510ed6000c46788db9262062c48548d785fe0c04498890b131a1c5c4cc48cf86ca20f43b988cf05f20bfc4ab898d133206d4a0e89911785233e1b283410f421d6c4b248cb8dfe1d6432f93b2919315841c4838f01ea37149ad48c5800624c23cfc58507160e3435184528007000c3cf89b88f6f0e241c694050abe37223cfc00313ea0d8c00188ef0ef3161c1c5838d0172445c9c9400380061de446740038ef22354001929711761e2c72186a327fa0e341c58589116e1e1c22e80bd0ef2046c46488c529ee232a001c77900061d9c471477980061d9c1b8838d13da02e450c87558d46483a2dbc46511c516d61c5838d11aa233c47191dd0d4648b207ec747071e0e3441f87a726b6242a001ca231306000a004c1092151000e001927302a21d1c4d880fd129e15741c6838f13860d8c1a08009132a294484f83010ff60e04473826f13a627f44c6937112ad002608e81510e8e03f44a7855d071a0e3c4e190a70682274c4fe8009141115364fb8109130d03f61b185ad0f6a1ff40bc899d028616bc1c480fd07de40d207ec38b208900261d288fd0dfe059c3aa865f23c9000e4cb874702a20e3c1c6800313720dc400487790f6a26942d888ce801323e42b485ad0aba15644d089a711ae4f5445094791351000e00185ad02e603f4004818c81fb0d8c3a38151071e0e3441f87790ff61ed44ce80fd02f100262ac89fd0aba15a41b180030b5a00243dd8179269a045407e899d0ff642644aa93d511b64e4c4f140fd87120e2c0a18f3507de3cba004c363068222e440183811a8228a495b8a2904c216b434d876b13a626640108a2b014a1af432f808512ae20b44b64003932e1d1c2d681510b6e0024001838f0b6a0e34077854d132a1ed43db909f0f76429c4e1894f0f0a1fec45c855d11ae0d041b18d4114a236fc0a280fd12d61e7c9248735253e28a246bc8f9134e267c4d0845f074a43fc05284bf0a82251c37f93c906964f022a6c997028204fc08e811501de25d44d887470b5a05441c7838d06824c2c3fd87fd213220fc4e1854d0aba235c4aa838907164f541d290ff120a40c423b89a38136028402f802691af427c46b4975827e047408a80ef0e8e16b40a8838f071a25d44e1894f0aba267c1a0930b0ff6427c2d690991346235e50289df0b62235a4d1ca2b12ab27644e68955253d267e4d38a2b134125d609f811d022a03bc45987fd133a26e44d4897523ee162c07b872b240a269a4cec341261525d647c87af12e9265e3a38151071e0e342b0834d107e1de43d387fb11421ed4a29945d0eae03bc37f8995023a04fc98589a7215226a24cad4b902f20d8c4dc499384ea17424c8c26912d9260e2c3858913e925c6331933492d70e3c1c5811d09a512762c792588937126c292849c90cb059c43281108e4302ec1b085790e4245ac1c2830d256221324b4c2db03111c5e9c7810905160d441829409057e001c5c4807912ce0bbc38b496785160c14a0481d9004d257e182928c83970d943a48201067a072a4aec205063e0a44115892f0082009a35ec37303a6095c35e832b05f24ffa4adc28b1b1116862d085271c4d253e1c6838f0ef125161b992be927f0cec0798675a8c605722b5c56b276e0f6407788ab287a3e8a295c675026d019e285883900ce22ac29588230d2124e617e82ff183124d62b383dc923f3a8448f4925987a342c3848d22923309f487343ed87da13fa487d3cb02c516861b786ad0b4123ae1b088dd84d245aa466c5512b110e7e148839e918f0cf4acd486b8996131c7ae478d85aa133c7dd47118416449a318c803104615ec7404601a13247722e8c6631199172e7ae8f63098e3d822e1c2a10b85172637691d88b8750640d8453f8bc218d2009c0130c6114e600987108887004c29f4437802614e21e6c01308850cd6009860085df004c21b42eb8026172216dc01307990b360098334857b004c17742b380260baa123c01305b5091600982cc8393004c15e41af8026091a0d3c01304890696009886a8343004c0e44137802606ba013c013004d009602992368043246c2a090fe803705040a28f508027004c012876c802700944d780210b86006c48781370b960d543c694890cbe004c0d08a2c8027004c0d290b311b90696a98855d13a106864758935133a2642010c5c30026006c48781a5034e068484b834f0cbe1a1415982f900420b1c37f89af07061ff4853918b1441008600d890f0b8606840d290970d0a4314010924e8567069400d890f218a008492782b28b87006c4878919118e006c2e885c306aa029462849198036243c0d281a104520d54463490986de42aa452c8a5229123b68bb90a12105239604a93dd261123362ae88488037006c14088cc91bb0e0c5aa83011325234e1a088838aa6199444148cd804a1daa463c137135d006e012801b0ed5) (ReplayFast.packedGroup 6 0x4f121facd1d032a064c65283f5120d181e13f87de87eb2a942a983f504de231c68f43f587ea181c1308ba306ee154c0aa835503820814366884f10b2429c3c595311a82199432f8365125e23dc63b809f066e439c3ecc29105b51b361c288e48ccb154c6a08dbf18763024a8b958e8c0f0d042a9959b1746070467c88eb18750fd655283f504d22fe21fac3410aa62fe41b0890522d5022e13785532b860fd44698d3f0cca0c5418088a911561f64442882329822f14366859b011617840d886070a1e223a483cd1d194a34645528275071e347a482c57919ed23ae4c783012b2d1aae2bc88ea8c2b001c163428d8d561d8430a8452838309fc102835506ee05540e193a703820acc12d8ad101fe4f8c14685432ab1240e05293ec8e4309d4353872091ff09bc46348f986c20d12477c27f18560d3c16681b50ce65182441c34b1105239e9d3873a91cb16642bd8cf891c70bfc9d048cb91961d5a46fc28b24a90e26356838891b70af44ae48cf8b0e233a46bc08511c1235633588e4919f1a9c05e95350df923261a781b5051627ea450c36504d6424c94748978ffa3502421c20529ea439c34d80b124a520d61b2833d2452098c849482b8dea0acc12d481b8d5a563a3cfc6a32b1d1a7e17c92028c630a2c18293fe8bef08141b98daf285a4e9c47b81df0579164e2b087a71142245c99a454d840a09f44f04101820243fa1c7c63116a908c61028230871b0cfca0d4003945223242bd80030aaa0e3c1c692f9109e1662188c36129c9000e0018311141d147603d80268a370c044de44d98b02527a269d11508b912562c7824703110fc6104820722490646860819086230c44485438bab8a146c3fd431186220e2c24a43b386b20fc41d9889711c10fa604d80a1004d0f6e2f885ef093d0e2e1ed8a2306220fa4514850f137e134c4e985510eee15ec3a48599071e0e344268859107e1e2c18b838a89a709144f68a190f3e26c21d6c56f025e091c0d383ac892b142c4fe43f58cca24821edca2907b60c441f4c50714110f6e18885010a1615ec2a98747071e0e342cc884d109e216441f90a70f160c5c18787570dfe27f42b78473097a04241c5c98d1b7e26c21c4c20112110c46188875100061db2188c3db1412288c51488c912160c444d883e907120e2c1fa84810eee166c426885310b2426440d878b0fa225f48ee854d2a7e09144bb43f58b3603bc427883113fa0e241c7854f092d0fc60238843250e127a1f4c36501de15ec3a4800307120e3c1c5838d07d215442c9884d109e20fc40f841f0cbe127c87c8e071bfa380425783f10a410fa62fb859b139221643bb878b1b7e25ea188c31100061dba188c90b145223244d883e907ea0c442a889d2862328a4464857b0e9220ac18843f586ca23842ba874b0af61d240a9800307120e3c1c5838d0a3a12548f392771c0e37f4187869b0a4213648b483f107ea175c13086e887d315ec26988e1276226c4042857527aa255c47389bf04de0fa22fbc389071e153c34f85f68eef11cc2b788350e3a52dc084938f0eee130244bd39d093d20d62ba84730e3a042428a84bc90570e3c1c681510afa479a2eec47b025203fc86445b79056117228ec54f0aa2272228dc1d312e5134e1ac8389071e51d437f89fd0a9e49d42cb43db92160f6c46484d30a3626c44fe811f14520d944cc8717131a55146df43118b2e21643c5838f071a0c448f38317061e1472188c3190622147646b837e8a37000c0c944fd8dfe09ea269c8c90aee0e2c1c784d30f0a21442cd43db87b6232224ac3590aea1774470804721f20eec2fc849e88030cec07b83011b950f6e24a8481098a000c1c4838b0a3a0f6c7038dfd07ee146a1edc4950a3a120426280030716100428d83db1c31100624a851d07160fbc2008e1887b7017c1ed84fc8a3b153c2c08749071e0e348f34495922a125451785590b6e0e241c7851d092e20c442788970006261400181e111bd147646485770bee15643a3838f07160e344268859106a20fc3c584d3062e0c3c09f837f136112564648577098a153c1ac85750902000c1c4838f071a17dc28e884d109e20c424b849501de1bfc0b8849f273a3824703883e9193283c001c0031361222620881368eb7429c3cd94530eb60f623bcc58b12c516d638e827a853f156442440039112000c3bc8173137e239c0c588db14521d9c511829f0ac2282446785b50a1a27f23bcc77911cd2316002854a91132864514879f13d91de6498877913d91bae3758fa72b8d20662af83448f6f2224386477986c61de23cbc629059116de1c4838f10721c248cc45b59192242a1f4c3890716036c1f488190f2d03f613a940c80072314001846501fa26c42db845f139e1edc0c5890681fb000c23280fd11de23542c285b481fb2314001845f136203f44e287b7031623fa07ec8c513621e7c07e818b122903f64d8800308ca117c47c40039362000c07e88e3120a240c49d89270f3e1d9c496479f86ca1e7a481c00301fa238c48289b1031624543b38902920b24dc0c589109207241c1b2879f11fd0eb61d692f491f30cfc3db89d9139e53bc4e248e391ce28a407e8a2313620cfc3b38a1904ea42544f648c993fa0e241c7885d8ab603d46e2945e81fb03f448185190a0223244fe479fa4ba20ac3cf40fd91ce03f4514456b874a)) (q (ReplayFast.packedGroup 6 0x17c90e49219b7e2c6248ac4170b9a171439e4911a6ca127a487c20504fe08a2483cc3110362ef247ac5a1185d23be2068085224d23963848b1885fb0bf45f048df80ca009a469c5cd0b8a1cea006c019001a044230ac06d004d0b4e74e8feb01a23bd2010c00b00421d9c1698d188c030c04079926885a70b4c6528aa504ea2be419f8d1f212a33da242d3a928bd0b4e6528aa50016008413a861511a6347c24288df0c02008422f800b0ace2a94052868d0a9a111c169840d0eaa33da46fc48504ea18041ac827b014a1a342d792de91a734646528aa504ea237c4698ae319a6253467048d395f20cfc68f836511a5237e552802111be334c67080cf21e5237e0108aa50316347c67b88a91689234e13a909501fa2baa454c0b90b0e16c435195348c2b062c010c0211a2d18063008ba280431dbc65288a90c2a347c55288d30af6002c34086911a0e166ca5b8501004255a246bc33f121d1856552876f115218540ca48c184f6061c2ff820502aa0ddc1fc93430dea0acc47a81368c2b181c30a8d1e9153230468f8ca5154a22a4469c36510b21e2c469826f1745234ea418ba29183064c6528d1f06ca15ec552876f001622a442690990eca1a6c42987990d060d5c30a827f040a24bc1bb8085138e096a30ac61517f122a64668cde90f30acca7a4873813e009a436c1a711ad040623b8100908f024433382228def1bdc074847e901b1a2433b81368eeb0c140da828b171217040ec943b040e03fc01346af8ac225848fb466d901a1dd443c88730d5e502c3364845868242d49854821869a158433193cd25691fc661c87091a0d1bbe2a9859921d2215230ac5a119ed0b4e3f88b12851b0d8c460400b9a3a0a340058ca5154a1bbc24282d304de1806410948285a70d045d282d30c2a1fec84f860090431fec84f8b4506c62d149c98cf68ddf0fd41468ca5154a2e8c0c586ef04de2d5468f47f38ab254c2377c7fd0f364dbc57c461586ca2d546df826f16d618c45854601920e2c2a2fbc6af0fe62112169cb7b05a22c2a146caa507ea3294005828d05a617dc0c6837305a60d040aa94f50d362be4300826104ea185434288f71a3e1dcc4778585124e527a30ac34119ea346c1b285850ee61d94a4f8c3711660be41a788de8c0315840aa95190c02070c6158c3b06ca161472346018c021584a8c8341070251bc3fe86ff0f36517ca2980ef0dde30dc1a78daf05161852377c341122222a40028daf1856425461d45f7954a0fd4652800b051a0b4c0c686ef0d3632941fa800b051a17dc55282d3068221b413a88470386234c2b08345185630ec4108c0891a72bec575882115a521b61fa800b051a1bbc34d8ca50bee2a94169834107021fec84c876b038621b42b083451856216c61d486d95f6216c575484799ea31c468d882185fe1c362c2949e8ddf32941fa800b051a2a94169818d194a0fd4005828d0bee2a94169834106ee1bbc130827521be1c3423191f112422be40f4886c8e1b0d046388af705fe306c2b08345036a30da377c3f500160a341bb8ca50bee2a9416983410ed60e04231827f0ffa47c486f81e9265e2be22fbc36506be31da210c5e30e1a223442342d38682181c0c584850dde0e043fd909f213217dc34d82d308424e4c95b8cf88f6f1d348a745f7a9ea062c242860706821bbc1c087fb2132427c24282d311ca10865a391dd16710a36652828d00162a94210818d04fe12141028aa502a60d545a287b70ff626746df89211a3e17dc61c47b7a13e4e4c4728cf906e64462210c48506821084377c2751a362d0c1688669a9ee31f2242c36506c62d1a210c34107021fec3fe909f214e0b4c95a8cd327262cca169ccf527262d0a146c00b194a2a941fa82d303160ddc0aa8af90c0215841a288ef1a3e337c2c28561068a053c3a39405011e289420787a70f5a1ec49f982ff2132209441f8821115a19a4146929f0dde10841ec8735090a1eda300c3651a3d0b4e1fa800b03160ddc6528205154a1804130827505a6337468d8af7011e1dcc9f98c370cbe4f5a300c91511a60d945aa940d0ff633743008cd2924f24846d78c3885a7098413a825519ba346c57b81d3011e0d9463882ff05a524565718af713162bea452c5231141002e0058ca507ea22945fc48eb8cda21d442248a5954a23ac1348cf7114a2d12475c8eb17f1244667590951a1123ae552818b15f24e343fe879b28a603bc2b09585010a517c134836128de1bfc424865f0aca16bc2238d070b5a568a005cca511d60fd2001c003001506660018198908b000c422480d80062032423c003108d1dd6001877491d723ac552834112222f9c669836104d20e043fd909924523382488caa506222fe2475caa512222fe49c687fb213e2d1405b88ea92232a94488891503162bac7288afa92430bfc639491583162b8a488c18b1585242e8e8915521cd241e5d285b117312416ad5926c91d74cdc5fd86fd19f12396472941f0b62318a472cc77291633e2469cd1b28f63382413d2530eaa209c184951a91570ddc0c441c386ee0554342834f040a09fc0e180b5274e23dc05182b327c62b42454c45f0a3215aa447c6630aba4aac40e8821213222a4518925c8fe302dc05c8bea8f734cdc3dc80d48fbf0e6424d46cd881618a49cc43f587ea345a010c0210fe24f12332c685014a) (q (ReplayFast.packedGroup 6 0xcf484c878b07062cf4914897a967b420c5c04b399736231c6814b3384de09a45ae4afb979a2d4c57d8bca9627322495d8b84961724b42cd4a5b94de098c52d4afb8af21bba57bccb517b22e4495d8c9095d734145ce888b19ad2b8e4458b7495a7258c8684ac3879a238253dc1c5008a01044704963806e258a0dfc1bf007a180a534c13d0ba9297e83f81fc946704f4acd48db840a236a518c515240928be533844d14f102f653b8a4f017a2a72516ca2d149926cea088167136500560da942903fa017400a809913ad28b653a80bd15351bf653a86fd153528ae01e83ba9453471c27f4a2790e6059c95146c78d8e2aa2511c6a71a51288667e8bff0d5a34a250fd1d325e928762878be293fb27f427d441f883e2fbc05c8b14943315e49294a17853a574246dc1dd11b64c3419b48db8526077c46d4a138aa2153c66c4a0f88e635aa506c3cf0c3a13ea299c5332431282676f80d11d1d281e23c8438940b01fc9674a038b7e436a41bc053106d28062cd879d01a927f623c873c93f7043c8f549f788e612ec4f8807092ab0f3c4aa49f58c5253524f9c207224d12ee01e8039097527c602d805f24b127b60ed862e93d71cdc09b44e388f2138a0f1c1e309ed27960b3894182562502271c73709c512f6119853886fb0df425e49e389f611e445749c393c602dc4e149e3967a02ec58b49df803e0044a8484948cf31d3433c88f6939b16ec8e546c98a8a2732363d1c10d92419c363906e8d931b14364906893b3055c89549d7836a4ee486249d380d646fc27d49d194be49b2408c0591021273e7908fd1027e3d524e6c54329f60cda4e4c02710e6449a4e1c0b917e1107e05d80b7167502be2078551015e270c20f49a9877a26a24e2c129052d270e042865f125d26fe36f863f057926f69148a92937300f420549b78a6a4dca099c13302560fea4dac35f06c229a24d9c34f26f1040e08190fe936311cc27a8069240926be1b2835f164526b607a8cda8ae315c421b49aba1224e324d4c579081e11524d3c2691c7d0ec6a498d872941028e1d880a30241269664c85a117a925461028950934332340478ada933f00f472f496992d22a7a4cec1572909266617d8bde813f027caaa43fb87f602740134997946628dc0798a7a932b452c09045e9a0da41ac79d9037092617a437685c293233d7c0a08f288cef19dc755849e9307195ca854939930624e4626498d8d0a509a472c8e5167d262e13a826917fd260e49c8982930f04cc0958026930b06d4141909693070c04606497d85fe31fa4bdc2ff178d25de60c8cb10e1232823efc7df024125d62a88a9692e70d540a9833727e2081435f496d8af22a724b4caab0e1229f2488c50b153d203619593668d170a2c17b46798d1619e409b43fb87f6009a3e9c60701991ade102827d045108be1418902820b044428a849c813f16440c986b712da1f4c11785dd020a027c4b489ef0132009c0b381b512221c540c9858f03120c9c1aa897307a62034a73909692e7064c2c78189064a0afc19384fb03ee48c484b496d8b22064c11785dd020a026404f80270d6e01b4290496b993a02ec5ec4969845e16440c985dd020a026404f8059004d255639c862e929f228c2cd4105820a23844f749378af23412082c591032608bc2ee8937030627bc2c88059020924de4f785910326163c3e98189064e08bc2ee86b706aa2444856940691830f3c321840a855b001c15647d38b22064c11785dd025e05fc3e989ef020b054c08288e085630d941b78bbe820b0414488823305620fe23e9c09912d51ade2c8822f0eee1db21f6c5530aa2339a117c59107da1644117876c89b70ddc4b4439f85fe0c04608406781ee019a117c94f0b22064c117839f0aea1d2c2c7835502a611cc9af85150a962444257871302e2026420b85c509b6009c0d580ed0522561a26dc5910326163c02f84ff29aa0164a34439f8aea1d2c1aa8153026204a4097817f09b61adc4ab800f082e173414b93f0845f15d42c8819306aa23040b889110ede08bc04c809f048e15d43a5858f06aa054c2399533093a1c6438987d302de18a409b873d06ee081413f839f27e123062ba859103260d540a98167118224443b78937045e1f4e3a5858f08e654cc24e87130a9618a439e81a128d210543e948c18b2225540c946b782a64d7c119896d07f10fb61f6876c875f0ebca5f43fb84663e521f6d3b1014a15cc0c9858f0d1a09ec4b9800d12ea1dbc46086b712ee14841fd84610a820fb409046b7a5d23aaca6681a528d21adc87249778b1e224427c914b27f525d69d8819312e609ec34680a5025242b48a5822d02421b9c3b7497384f61d2c9d885730b1e054c239935f095e152c2098411048e069c0d083d309392556094813102a625549af812f046605fc1aa817d048e02648938547066e25b67e5891092d7027c123493b840a09f449d49478b1e030c4a382da92c700e447049578222009c04c88e092ab16444a7876c85db0a44176494f8b22064c117c9111d5615d43a5858f02a608bc4a6c01f128f11ec892422f92221dbc2ba858f0d060a0c1178327040e251c01380590929251e04f8a4a845f0d540a9822b045e06e404c87250b9a105c8c0493b86aa50aa46ec33b11b921ce04c8872926f1a0c49749318a16344a496c50b19dd24a614883f8924f) (ReplayFast.packedGroup 6 0x309414487ed02c23174031837719aa0e142cd85290a020ffca9981ff022a1f2416b825e80834724335955502c2018c4719469018a030c058809f00822a5c5cb8ce9184a23fc1378301142621b433d48e3813e19ac0b08a9719ce2e5c67486ef8aa623fa2becb97067a2cd462e857d0d170d8c471466b82c2323218aca97019e3352187cae52426309213bcf9b0d2d063e3338271062905860b0809f0aa2063c18782770cd60cf41378c8106be45ac2bc8b388cd7027c1878bac84ef0c3caaa8277031e058404f91c900c651a402080b1175a09bc048867b08470c04621430f884615440b0818f11fe233442c878b109a5544395958f0d36555413b85750e96027c54c82610cd60c3c412857b0e92027c8e4858f00c60ddc0aa85511736103c41f846f0a961a2c3e4825b25e2083420b468b8b1e062427f80b1135119ae4638dc2884715440b0818f11fe233442c878b0fa209dcaaa809f2392018c0208b70854b11bc41f4277831e55540b0809f2392018c152866b08460cf413b8aea8cd7063c0b0855111fe108e0c781610aa2018c8e4809f2aaa2564152c55128d202c41528aeb070a214c3cc8bad04de4e22152c551119a21643c588ff0fa251a40618b710bba259a0c7c161013e15440c78aad0af6166442c878b14c20cf46e181dd85fe2a020c7d55500c647240b081dd013e15440988041042a063c5564215867a0cec52941dd813e077410a8a65155e2a14335954a842b55042a8857b0b32213c42c90a70f1626d46e1885505fe2a0a0eec09f2a821544098896d031f15ecaa885990e5621643c58dc305f24b020b0c99b1966063c8e4806303ba1a2c2a8809f171a2a3c2bd859910b2213c3f4881f042a0a94aa38091189a0584140869b08460be437787f781622802377c37704b64bc419594090929108e2a8857b0b32214c3cc809110a21e942c7837713b6052a152d5470aa215ec2cc88510f4a24e460c8ca1029b03dc0a642158aa22a3c04885750e96163c0aa84730eee152c49c8307081a108c32f849f0dfe1d246268c1906d60a041a18289054a086410a8dd50fed1a2e04f8b8d0d1632d4549809112e91a2e2bd86ef1961063e04f8551031d0776aaa89ef00c647242ba874b28d2030c098858f06ee0a040e981af133a258c26d41af93062d4c20b404186b251a406280c30262163c1bb81550bba0a2c0ee8ac3079a1a2c26d923900821ce40d782c696f715e42bd8c9c96db195434942778af24d8c5b6827710b12d0e17f8ad6831f32cc0c7956492b32eb42bd859910b22eac4ac8b7e862b0cf4a80831516852dde14086b329292dce1b991a696db320c3778b8096d70bfc5904b5786ca2d325a9c20d04ad2d1e00388da92bf326c0338c9283bb1d2c0a9835906e60a2c19b820b2472077c0ee81af079a257a5a2cc4110aa2dc2441c6a704ce220a5a1d309012a4f6a52dc55515c925d62a889749387142c5cf496d955e29944b686ee8e53270c3948ed904723b4232dc65b082d078e0f184f48cb7196c19b49c39fe23f0c11b8efa817b270c05e49c9846627223bac3550ee9211e13988469037154440d493f860224fa3c6c4cb0f1914de2a08536857709a452d42ad85760ab2406c34f10192cce1a7929c8c7b0cf431e492b874a24aa4e5c50513950b96172910c935f0d8c4d74b05813e008255ac3ef21ed2466102891894a30dcc58245fb8bfa17ea4b2c329156924ce19f89648a070d8c52840238a06008a29bc53712651e0e2838782859b0a041664ad186ee2b423d9c5830f65226e1f3889a962f0d5c34183dc96270bfc62e492192424d5257dc36106ca0d8c58b4ae786c20d9453b4a878aa62a1a531c50b0a9e298a543c3410ba929ae1a0833f15cd298e180833b0ba929663cf8bb494af06844dec6d1093d24861a0884f10b2429c3c595310eae248434f837e934b0be46b14209840e082420b497b836a4cba031c063239125d637788550cd614b488848c785fe2dfa337cd4118f9018e031809f0cde2fa46748cd5106a168452c466f80c619bc601855112ea231c1378a7492eb027c5ae466f8aa2027c031866f1a0615ec2cc88590f1604145cd466f8aa215e440d859910b21e2c5d6810586c20412234c83515d10416131948280c732642bc8063191e16644269099013e26944bd89bc80c7018c5e58c89013e2e0c64892e7150d018e2c895550aa211a404f85750e96163c0aa806308e61ddc2a5897506ea04c4a3489df299e01fc8e180cb082e2384032866f020a4964261849e80c755542a88469013e25d41ba9469299e470c470806313be0442031c37506b21d2c5c4807d272a032c33780630572127a234c09f0b221aec2348a5716262f3252bc28514ae2f645e98a6b0d46298c7f84a57850a2bec7f88a5b14ad2c4e64b8fd919392bee35386ad195d2bde07a8c1481e303c49144a99975a2e5c46688590f16420c5bf4a6f953229bc3528a9c94c7296c5e9827316a5296e1368265171525ee57b897b0b42269252ac6a5192d25ee64d8b13179925d604f897b151e25d4abf855114b615e42cc884d213255e49148a74936b298c6a08a5492eb26d454d857912ea45ac19e8a6092f7027c4bd49a595f62f5a4bdc97b1666269459ed59f17b125ee4bd89a5196525ee4bd85270aa233546748e2717d125ee5e48b390af20e148b5884d10b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c66c412595ca337c6748a6b098221643c5941b109e1e6c909945f214e141c1b289f924ee1cb439781251fde0be46738c5d103e1d5c14593eb172d04964bc8c27024a1d5c3288420903f0d942bd916926aa0494427879b122d206e0118c8c86f70c0419d837a8f670f340b8477b823e047458e477584fe0dd41aa8155040a24ba337c2ef09b513062bb889c873f0c14a2842eb86c236fa11fc273171902be14583052389020e08f811d1489008e0208023010608fc010934b10b21e2c05782eb024e0c6218bc39f10360e0ca5d826f17010bae011804100424d2c42c878b2aaa054c2c8831706e613041458351032619bc17c877b13522944a04801f0186082c17588e68cdf0d441b98153070609844d48a510186082c978862311cd15461058b728983008c04184230046020c11f804100424d2c42c878b015e0c661c1826f17590c5e0578023008200849a588590f16020c5d68105180502be011823f008200849a588590f16141c2bb955501061dd446680af23920704337812706aa08140a98377274e07044b783831a56098449d81b50e96425c9f1868905b60bc2057c205269621643c5884f214e207c3f4884d0a0e15dc2a887b302a60e7c4b788db06ee02bc1fc8287188615d419d8e0318fa061ca638b16815f0e7c0578c111a823112057c3550aa20cec7018dbf18fa320c18983170632146c4bf875918d631bc37f865f081e02bc2b79461107e0e640d4846f29f2130246dc9af1b7e2c6a466c021269621643c5812711991dd6020802126962134412808311b61dd247ac30112dd236e48c94f501621a6c50c8d028eeb55541aa8023047e0104010934b10b21e2c42788310aa2020c2c888db03261c5c47a938d0eea04f43a58d1491eb04f45fb48db8046020c21180230106010411f8021269621643c588cd870609a460148798a0e175240dc33d06762dd211fc083155908360e990e704b22ddc1068a56827b0a2c18281b5057e51fc92d412785fe3202041c0230aa20104041813d0042554447f87332aaa049c5bf80410046020c09e9555024e1544aa8872b11fe08fc3edca5116b908fe2a888ff10362e6a093c8cd0aa2563c34d80212aa21ccc3d98127047e1f6c3a58bc716420ddc49d910927c60b6a3edc8590f1615ec63f8bc716420704337423f919a21643c5855100425544399881b1fb209a49c68c7d07060be463486831365049e01085510f66049c4f7874b02a636bc3ba8b14824f233442c878b109a1f6c2a895510e560d942c889a704d20c341c182f903260a2ca1d835106ea47b48a68127025a071c119823f171202c42a389c8827b020c0118551027a21e428389f90e662a042a8850726aa21643c589f90e5629840828a5114e90b0e1958321058521e60208aa4827b008c2a88041027a2a9428389f910871ccc540477f836a1ada09ec13d0106008c0208aa5133615443bf874b10861dd45264843ab1615442839355109e1e6c3cfca9f0d3f517c51c466f86825774337413d8106008c1b2857b0aa20104552850713f24d54399884f10b2429c3c5813d15060d045aa897f0eb21754130869e827b2a94283828b155615449aa884f06ca15ec853834112fe175437f8de48107008c2a88843119a23fc42c878b0fa2020c09e8b6f0f3e2d9a09ec0830046233442c878b0fa2154402080212aa21ccc09e8c0b0f3e301a09ec5512b1e1a6ca7a8551119a21643c587d1027a29645dc413d919a21643c587d10aa2206c7ec8c2c8107008c42188cd10b21e2c3e8855111fe020c5b888cd10b21e2c3e8804100421544aa88733181a1a0c46688590f161f44427879b280a010401085510f6604f45658b1911b62eea09ec8cd10b21e2c3e888f48107008c42188cd10b21e2c3e885512b1e1a6c02080212aa21ccc395850711fe0d942bd8083027a29a45b18a33134e0be4130894516a1020e01188cd10b21e2c3e885512b1e1a6c02080212aa21ccc0418341181e21e4a7a8bbc90f3233442c878b0fa2154411a89068107008c42188cd10b21e2c3e885510082008428383650af617548b489a704c20be401095510e661cac28387b306ca3104606892101062eea421c02314fa15ec3e8880310464d8a078c27d1085008e659899b10f201040109555151e2334426884f2132207c8e7897513de1d2c8e480f1136a1fb45c680911932154495580230cbe52dc62449b586a22e2410589a985160c14a0482ef23a103c602080210a0e4bac078497580820084547955510f24bac4f78975183223344269099239e214c3cc884f1062207c2a88c4d171a024464c92ab0cbe127c37f952919421c6438982b3138e4b4a497c8db0f6e19fc15e82b32869236e13f820506ea0d540a9892f11ee026446d833704aa03144ae48798b221dbc0208021119a213484c91cf2aaa4bac4f78c4d0082054c1aa91c900420dd44ba8205030e1edc0dc887892eb141c078cbd501e232624b6c72b14a1259e07b878289ab1ccc26a495990aa28ea471c71d12b521b602080208fdb46f462640f18aa203c23bfc3711bcd19ae5ea8cb3245232621ffcb150d5a2cea16bc7fb0b26520a12fc50b12dd05861b28363166d018e35193fc8083555447181610cd6010458991c9013e2a5c62e8b9719d20d7c3bf833d0e9215ec3fd8803293e4264411869b2b3a1a443958cd90eee) (ReplayFast.packedGroup 6 0x9fc4b24a698ab651624a8ccbf28451dfe0ab877e852f05544a84227844e2eda082c0eb052d027604e81048adf0d549d881710ade3dd4114494782aa251a432c865021d25360ab894c92bb09fc4ae41cb84c6072a4b2c32312c9135601884d4923f247c0154a5b853a0a6c3c147718ee2552410d8e748ee33e943b88ff8832306441af9506907330bc41c8cee8e4f419c81b841d1d3d1af634d86bc854b0a943934a019402500252cd1412659232e23088ca94af3d4c7f584c91fc129567b890650992413a522d01704323f3a473c6a511cd1c866798bf719461c846874a3b94de1ab43518a72946732645ea92e71719288e5d092e119e5220e65a8c9d195e220c5c844b5876a12d250cc73315ad284ea1b8b3a940342843ff49fd87d205c24fcc631150115460ac85508a6755c4299927e808301048e449d78a1e333a081c4770205235e2dd85bd11ad26a62ce86b4859b08144c2867305991e2619583210e351d0e29a927c8e3700ecaae471584b2095430d83b48083010401142439ed6133c82240418532089c1bb85910e2a030c062804104861d0c4e3819480830a641138715018655544d48299044e1c541bb80c5018655549f085910e861114124899b02aa0d44225923913ae15cc02084c50eda1a0421b873f0c8218bc37483f30f111c56aaa8299044e266c1408299044e16444cd835106ee1db4a3a871b0e2a276e159825b16ee0ed24ebc6b30da215c43b649c7a7c21112321c6430c9204da44fc155113d26d69038a5e936727f427b49af84163e52020c299044e16440108041032a17761bb85dd27c20b6ca578494935b55f4ad64959a61225620f1c06b03c526962268cb28cf7154c2a78cf0844f027c8e44225844e0894090409f8cf6027c5ea497f8b8e511237dcb4518490a5e37d82969147197c45148eb88c2145446548e983fa01d4a9b46458c8a4ef2133c6a704ce38f2451c40d2a0921e60588494905b1ab452a467b813e19ea3a0c0bb1146165233dc67b19651c5e3538c9c8cf72a3c1f6c5a119310e3e2f188ea843f0cf4131821e824b288c6814105840e3e5204fc09f1776027c53a809f020a19ec5ae833d04de2fbc0118c0329de566c5ff854f0d0252dc5fa4105813e30045f7898f109e2164853878b07da25fc32f86ff020a300c1a0838f1b8609844d241059802154c5ae88ff1805027e04f8a7d185e1684621409f824a027c33d95550e2e2984aa281048e2f24443bb91e2824b049404f867b8b221dbcaaa80230d06509a1fac03723ad0496011809f2aaa049433d81051006208c1fa854f19de1684689467b973616845d643f5870a2c2a092c3530e3a52dc9c794750cbe02144168b9b0e422ea204fc1252aaa0fd404f800b06a22aac2a98023098221e49b8884f15022a7c418813c87eb55041b08aab153629842a9857904c6008c3a091690dfe24448a1949323c50496aaa8125160a09a41b0916f1a021c84011898d1a4d049613483610b2204941fa916f04d20d844748717271e02141348d0112fa02ec33d412584d20d840aa85910082163c0928553271a1d0440186ff10460e145858473277e4e3ca5080052a0504960928d2c91d32eac6808d11067a15e42a7916a824b16841348591135a0fd4474826906c21c5c8b7812518fd26b62d08269008226b4474c92d11d234024d6c58f0b4209a41b081550b2211cc9df938f29420014a8186ff0e8234024bccb03131e2bba4bac0ff166525be287859a90f30bfc2bb835f0682154c43c45cf86c6173a060c31f01810d6e1ad8336922f245c68b495b81c246924a2c623026d1a263448719093d0aae19d82ab06fd24be32b81cc92530684a3a45c38b864472490c4110341245e2848cc6921312c422443af8e320eba483c179213e1fecae248d78d0e15c20cec30121860dea0bdc3590aea4abc53d40df881e236a001c1510005024e2af88d68007162419f83650e923f94a4f87fd0d4606742c4833f0abe0d947f295830a061e843fd809301be427c001817a91cf09b448448e38402098c97248db8afe4b0a393c34d0e4d23360da90c513ae361c2e047898f120f522bec55d0af90bee13182fb0512072a155d0c1055502562af8667012a4c2489a92aa914f16bc80a489d89ee13ec23c88af291d206e1ab868912951e2631985c28eff08141b989288b87189490382588afb098c1b088a68a4b0d3c3bf44d58bd6170a1f6c5532a610dae1379596861f0c3c56480f715c10c3e07980f518450496283857b06d61ccc26a85252691008e4cd802319d20c3c509812507da008c020830f0042141c2be873f1036227438e938f2b16025c3c48c5d172e2a5c08f873304de3d6a44ecc2501f2317240dc5250a46311c3f6947c8afb04942be80230082008440d8717184a21b63e8881f9006208c9a5457d824a0fb41878041004600845098c8d103e02bcac5857c903f2cd44898c2489ab473c08f84d487db0fb4187c02319d204944f783590046206c187886d0a0e13044fc884f10b21cac39988310f1631740578cd914a204f45f48105172d0c3e40d80230082337c26088590f161f4461241258046296c0118ae50082008c40d8125067e337c28384c1109e21643cd878b210a484ca0d80ef061e30a44d68c5f0e3a0c144ad430f909e1e6c84280ef067e21643c5941b28be3fbc17c830f18ba)) (q (ReplayFast.packedGroup 6 0x3442033c3010332035c0338ba1039633ca06bcd050af234545d7836b0d2101ce04480231336035c0838073004209148e4837704020522039c09f10da01ca06cc37705de077c7c987d905ed035e04f80730af61f443fd9099253e1cac40087991336008c34080890c0e010406c8377032e046428089c3122232fc448826f08c2035c4ca88e08233027c08c8072832f027c03987d11006208caa1859a81b301cc2bd809f0fa2200c4118691123a2cfa039c023133616440398197048a569406c8192832f008c4cd835928ea1bfc48e809f1262097c06cc59b0046266c039835928ea1bfc0448607013e0cec1808573109e21643f4878b06fe065c18994690406031407780d884bf0c045a0908f01ee1752039c3590046266ca3a86ff0112181c04f85910042141c12f810711f61c4c1598073029a064c100859b01120ddc19d8301109e21643f4878b06fe0e0c0cb831304c20bbc0ef820304b2095c07782db0656499212fc9671a2508862c783ad1461080606194ae839709bcacb898e83332a8c0338aae832f506c0208317150905361ac892881b325044fe40b3a942547ca49409f93de027c0448023133632cc0a985910e96041c0c983770166036401082450b1e44ec2098149892a031403840d981f23132059c0890b22027c011899b06b251d447d87130566064c1bb80730342041c0ef80b3098a266c04f802301b22a3c1ac947500820224303817b0d0216445c68149010a4f1496f851f0dce1dc20a4c08901b20a043fb820c81b3008c287953d048a3212059c0210e7251a4098858f018619bc17b409f813e551c05988510f4a328402089390299027e2c8876d13362a3c6508089196615ec011868106b251d4020809f004202cc8e494690162163c09888530f32213c418884d104a551c37f83730b22153c07b849b09320e64297846f1932116422a869b077a13fc27b87370a421c9423083db02421ba413080d68167551c2cd409f8dfe21e2045c20506e61edc159827f040a0dcc3db8ad903be2d1c15e822a811302248e4809f01b202cc3e887fd0f364bfc56280d9011602cc8e4809f0fa2200c411857b01122be42cc408b81b215ec045899b004602248e4809f160a00840a487d11006208c3488bf5048a28742cd40d98112300a045c0d90116472404f886d029302245198a7481b3022c28380232392027c9d880ef01660cec18083651b9502ce0448bd48117266c01180892392027c5ec8a7706760c049a5884f10b21fa43c58dbf07060c4c1308a6b12060a8c9d840898112022c2d091c9013e02cc2aa8c988167266c044808b0b42008c8e4809f0166036428085070a1e00840a48c9906761f443fe90a71a0232ec2a988ca8293091465d40d98112472404f80d9023355143e840d981120fb404540b38112022c2d0892d0112022c2d0857b2392027c06c867b0166165a06cc99b0112022c2d080230af6472404f829902aa1d2c1ac94750dfe3aac06c8021160a046434885971736324c29482fb060231840e5837528d20a1ca1241198116472404f80890b42036458288590f161f4451940d992ce33ba045d1c9013e02240459229153502ce426885921321e2c91487d112bd022e45d878b0fa22a3a044d1c9013e008c044875100ce2ab404580b3160a002c08c80d925fe0ec43cd884f12de263c65e40d98ea225e45778abb10a602ec132879901b104665118af48167065c580408b955a472404f8089068e154c0458119016600845828a6b1606154c0118c9d131e1d0442788eb190d046655691c9013e02241a380670aa6328c3558cf281172ab48e4809f01120d1c2a9875102322c1444186ab19fe022c5ce4119955a02248e4809f00ce04641a385530ea2008c2c88577098223744268c9d12d632bc441882529a221ec05288a28233328c687836104d2022c5d0916f160902264cd8089155a02cc6968b0514d6008c8e48021013e0914ad2859b10a621643cc878b05d625ac06c40b3a392027c659881f05d502262c88195155a472404f8089016624dc53140b38046472404f83590d0251d449886ff1a26153c07b8967160a29ac059833b160502ce2a7802316f6327434885950e82213c0428c87106211843ef4089955a472404f8089196a3454695830104bd02268e4809f05321c8435d854f0a160224582817b050a02cc6578cff06761aaa059c2bb0b36214c42c87990f160bac5c88c9d06ce099ca2d821d1f11022607b802308e21e0c27e85070112153c65188f51a1d022628382bb0982213c429885110b21f5c41888850f4a1e2c1758ca3195e2e4407b8783092e08041a186ff0e0a02cc24f865f011208843658a5b0d3a1a840a481190331298e65a8d1506c2298a581c6ab1a0523761b088dc91d7429c4754af98aa6300247cc35510e643322aacaed17de155447c487992ce328206bc0850142026c43c80d68bab153c19d86910baa213c18987e90405253e1f493c48cdf0a4433740b38166253a57bc1c908c2111a575d48b2802313a3a0c50f0e811e7638b8af88b2b516c3ce859495b309fc86f4ac98e921d1c6964ac3863e56da54cca1915ed29ce5398cb2843f06a410f4a1981e603dc56c482d8a5e114a38bca1916010d9e416871685630ac45ec8367189d26964d28c98950711346214a7ba30253ca539c4c50fd929ae5b08b3c92cb) (ReplayFast.packedGroup 6 0x5ee3f6845481c7163c0a486e7012e15d40bd850101c627dc4a840e381c6163c1ac85750e96258c3c183f70c7e535413191c709f10fde3c184b7156a471c27b417b812e038c0a4858f060e1a441ac85750e9605ec39582630852130c4b183f70f0628a2214c89112c60442131c58f02a611cc25789b10a9613e40d3817f0303020419b417b82f61c4c2579023115e5354a32862913e20c0c80f8fb3201e0f7c449417b801a53348119523203901ae29480bb0a0d01360c9804d032a00840aa874b0aea052403580d10d22035c39f83071d2640744b1842902f6047c7b181812a2650e20bdc59104de154a035c14901ae1a4439f83071fad01360ca8499016221fc0a4888312c605240bd826309320134348830700ba512c0fe404d898a1264348830710f63dec7a8806b221e01c40f7804d1f9a18141ef85f71fa5220e0bd8263098a126409789630d220c1c43d8f7b00d6443c03881ef1f9a18141ef8fd300a217da43fc15506ee51c40948195029221fc4b1849490ff0d643a5820b25e20cdc7e589bc90f707f44b18dd0889f113c41f42ed85de0bb4013487984fe4402436d229098121ae10592f1224e095486b90d9125d0e2e1c5839490c734a490f8c7c90b3446c88e45bf8b7e2252429cd2923ee2d2217dc2fb1cf921463688694909f187c968484d8c26497a00dc9cf00363c2c0a18f1a90873a1472d81411cd120e654c8a19158d20de47e80472151208e07a87a88efb3fdc3be8fe2903f09b413a8bce900749b452547f9a09e41b41f1903c8ddf1a64087899712d23caa1c5c6ef07163cb409f8f6487170f8c1c5813f1ed107760ee8a8e8fef04c44e247f58a2605ac17392588b2b0d54a8e457784d2130217ed4e305fa1652113c22704d215da3f7c08f227d1a1e2ae89e68a571a1c29547eda00e404c1f390148f530cfc3d489a68fd30c1ca3b4393860a0e4a001c2b500051f7e59589a517a91f66435901086db2f3c1b68b288fa317f449a43f197de1a8c6014041808204da198c33107e1180619f8600854b15843a3814f0ff60a943fe413d869e04f23e3c36527051e0e239847b02211dd617794db004d1c560f787148e831fb45398ca682cb22cc3cd88b9029e156c3fa88ef02c91c8627689150a951c2e06d908902b91c161a1854a8e0716eca4846ef9eda405409f8f3a8d97444c4d446ab823a047c58f46a1865e001c15f469d88b239442604211866e0bdc46982108d230aec18085550cf70524287466d863e5122201c403007a490a2fbc7c71aa9178e2c288e28047008c48b45d5804624922d0c02329b1166e01193d08b33008c69145978046338a288c0230a2116560118ad48b23008c625457b804631ea2bcc0231a1515de0118c168aab008c61e455380462df22a7c023174d14be0118c648a53008c64a450f80462a9a285c02317d9141e0118bd08983008c5fe44998046348222cc02319f511560118cc687db008c60e43498692218a1dcc6510cd90c2e2c4836305fe046c168917706161fba1c2c519097d06de9cc83d10815022e0e994f504fa022c14981b700de0e141aa8323261a0814862891913060ee406182db05de03041d6810f01ca0f6e0c2916503290ee604594f504fa0a4c1c28355031906de0db9285123106dea7a808b04fa0a4c0db822d139a444a1d6c62323d6250439d438b9e760f8c7994293a9ea1b4413e808b045a06dc1b9930d29ea0e2c159934306860a4c4b9891913061db40c682db0b1a11f42d3854a871719fca88408b923201dc1c5815306aa1dac1d6894b01150ed61b28a10875b19fc986808a871746e448c4385840a5434866417789a605da1b5c2b3076a096a1b3c5ef07710d0e3a6874f026d0c66141868529b90c5e0118d2485f7098463a8219043639c20efc1df165908fe1b183810ff61ff484f90a7280220e46804199833208fc65642eb896201ec05542bb804632a2131c2630547008c5ad426380462a2c52e826314e10a167e2907520d63dbc81d88371fe5099e1aa823310e608a212fd377026d08864728b4a83230cec0c84203804631e20f0cae31851077e5928b270ff22c220e5cbad111633a20ccc27504de2ea20cbc3650715052601181e08233210c55640d780461c2a04fc733164102260118767195501ce2ba8b170eea038c14b4067826a26ca020c1a123bd008eaaa80670082008c044899b0c0e01cc06b809f14fa2dc43778c40813f05244cd80670082008c04f85070a1e0464010409f813e266c011807301ae0d94044860700ce01045b89545072d052606b80730112008c4cd860700ce010404f8c3316e2153c47f4119848a307a06bc0670082306204fc067008229f2039c0670082310a033c0230112027c18080672392080406b857b06ca1f443fd87fd100642648538823253e1cac0398553150e505426085010dfe0084a998473025e069c43f4073813e035c3e88803104615ec3fd9099253e1cac044802323920804033807310da008411089d70b35035e04480231336181c04f80d7155a154c1808119070a340a08cc8590f160c6206bc0731a59019e03980890046266c30386c1013e0cec180823500ce15ec1b287d1293e1fec3fe88032132429c411929f0d22183c06b8553260650544c786510bc61c0c4ee85f681af266c0118089013e181c03980670af61f4440188230d22))) (q (q (ReplayFast.packedGroup 6 0x5c09682ef0826091200bc1070d021a443a886c1009a010400b8059030a09142a0807f0196069c013866f01d9005e1ac94750e26053439d8ecf020e1a043a886c1009a0dd40aa874b031214f448d802300e2147c00286290c56008400b8b7701b23b8480f8fb3201e08f41df850a81b30b7c0fb81f312060842020c14d0042041c34087510d8201341ba8041031214f448d80230a3e01c47cc87510d820134287805d05e60bdc0fb832b041a278415188bc80830d64a3a8719020e1c4c340857502aa1d2c02c81850082036403f80771211036606582b301b1010638c868100821044122c91b00e105361ac94750ea21b0402681550e9651a4098858f08e644ec12282a90822130c0a688e112821ce496483e885e30e6c00242eb80fe237a16ec3510f650aa60989469093a1e5ca9942a7811e534a144d4e929f90a1e18288c8816b0d946df87fb21320c042c4891323ee02d4281409b85fe0d941a087690d86314c49987c70136527a05ac1150e561de40104005952a334464282a915be0cfc0028cc929de32ea002cc8505522b7c19f8cd108aa0a245988589000a27045f1828717261d9c3428ccf0ac232ec16e85b1010a1ed484f80b50ff6211460f4287850e3212144c2a915be3344642836508aa0a9c5c9883d0ac20a22153c2a7190a0aa456f8cd108aa1d9c66782eb17c6070465d42eb88aa1d9c6678c8519a2070c3b98c1e854f05541548adf19a232141b28cb7054e0c44a068be304de0ddc1668b92855332ec668845505d6332406782a885d711541548cd1190a00142268a0117c6181c5c942dd99a22cc40b1923b0b610aa60c58b30854f0cfc9a0879b0ffa0d9407e8397134e157c1c68c57068a0fb461f8bb116ca1d9c04540df81be1e9a149c7ef15c202345ca42639eda3d941f18f68847f10747964187830e1e043be4005847e32dc1b1800504c6332407e899315be333c0a9835919a250fc5f1829329ee2e4a149c58904ea0d8c19e86671c86065c85188810ffa02c434d87d705ba07fc423426399a232dc22a826305131d9c6674287940232ea131c88b121a2e4ca7b8be2847f115462b823f04ea33243b38cd11292333a11fc8ed0b0e32ea113c10506b5080e26e8fac838326ac914419d8e1a2ab20c3c3bd0efa0f841f28fde82f70ddc4ed40fb8b1e1454518949313ea1272071c205069e06d413e881b05e2518204dc6ed0ca21cc42104099a39e2a9204bc065232d02264bb8363003a025c6df87fb213e022204bc977003a0c0438480f71a5a025c1538c7e812f00743848977013230041808363012e1ed484f879b0ff603ec96d8aff1756181c149409986c609a41bd87fb213e025e9c98d0081134e4c677401d803a1754044818b1595007600e822101322b2c6208977068229f4617823f0b0e09bc134868b16e22eec60689190fa6022a00ec977003a08846208341187e025c53e401d8baa062c565810f003902264b48977013631046198559107a2dc404489390d85026e1b28c4281333104619897706c6026407a93ee813325dc1b186c1188230cc38387010ab20d044c48a7d107a09a45b88089181a310c9ab89610d5e4adc99a860f0771025e13a823e811325dc0ad8c331882043c04c945f003a2eec3d3879b0f6209fc84f90990ffa22b499a865f0526246404b94dd01121fc204cc977188230cc2ac8822812f310c53e83650b020e5c5b895170ec90076619897728be1ec4456879b0ffa1e9c84f80f5067e310461f808712e2212c1e2941b177630945b8865f181a09f41b9891903a6537404487f12b5a2c6406180c514fa0074176408992820b6c6178221280229f2035c58911d9013628785990932013403581950aea026458b859b0dfe064c15d838310021e6404d8089012d026615d809b093216841bd88010f32080c04c854f2712165a04cc5a106f620043cc835928ea1bfc0c8808981de238404280d280d7166424c819500d60aec137854e80d7064c035808903821552044c149044d01ae14c8575162e09843a5806b11c202240c38377052e038c082818502de079c86f408980d64ec417540738b0a1f1a035c575162e1bfc348868304c203bc0398167045a06a42bb85910112141c14482a90fce42649148528809b166424c804d032a02640c982610d06127c05880e30aee01aa071c187040a0ddc14b85ff1055026604c809b8292155204cc19503261a0c24f86ff013603bc9d880990406230c0d4818705d5026647080990aea16540c980b10b22022407c802100d60ddc24a409b85320c1c341849f0dfe1a4404b806b04fe01cc78d40978b420dec0c8833b0ff615ec0ce9099050e0a5c436852e809b16640ca804d0326126437381490d220c1c04b80d70e7e407204bc499012e0524183869102a602c43a5858f01c605ec04d8521094212ac4b188e100f61b9c37280b1015612541238411064a4a8c0a683e907a60e2c22a409b91c2163c3738149012e0d642ba81530eba026c02182628137145447083590e96258c0a494cd02a60fdc04d8495048e0c9495189a30a650fde0a480ab2b2a01e47e5833706ee0baa0bdc8e10b1e126437380970dca0d642ba815302f600dc1318a0f0c7e06dca66889105020fa4175c5970d3a0c5a131c74b04c656c42dc84790875098e3a5824505d505ee1ac81530e9605ec1d985370961) (ReplayFast.packedGroup 6 0x408a1f2c4c90fb10f8e19f867487c30d341a58ab887bf1bc44a243dd838e32821e9c35f18a50f2e74c8e9d099239b21e1d04d20760d9c83143c18ac6333217ac4c9225a0bd47bf43bf87be18da1cec3df07390ee61ef925687670f7c8c443ad87be14421cdc3df079500161f38004872b1424002438b87ca00121b4c3e300090d9e1f0800486b70f0c0024359878200121a9c5b115d505c60a98170818b0f9406242ed86ea0bb2198c33306610d3e1ba8774861729acabc41c3838629b217ec58b0fe904ee2b6813a809f013c42642df8d9e0d9a158cbc9056103ee07d843685b313b437b42c986461a82163c5f3080506be03f81ae847f3cf411f8e60855b051426842a388b614b422b427f86024cca0e3c50d000905ce65681731a4e0d0413f4173995a0bfc08d817305460d4c6948589283e427c3dd87fb11720ab45d48aa9231a214c47693fd06162bf490f826113161a6c0e387770a9a50b41028259036a431419291fd058e250c84b42ada83e427c3fd82ff06d24b6c55442a3995a30fc19d827f85a234a20d2c1a51551098e32d854a8493138c39b918125ae104c4c3424588221ad2108c6e90d8d08363a1928b088e13e420889ea82e30d441568170833718b40cd4201a8d224e20e1c26f156d06ee547830114f9069651d8a6f0d4e29da0c3c41f1459061675981411d89041e01e810682f715142a084ef09d60bda0a6ca0d25b9052607a8ca0824b0fc4352812482771c4c23a412f9a1a03d457e412d987e0c0465641079cbe1f441db40fb8ace19ea075c54108f627cc01340d7877e0012062d31924222f92050c37704fe074ca7a891901160314061817d0d0a53744ae82f7075a136a03ac0f301ea2da2034cd130e12310a025c1191549002e360800b0b1a0362005c00b00961a141bb80eb031604ea005c04b087a10bc21f86810016001423081550b1e013431f85170ed9013633e80d70391012e025804d0c9e0ddc075858d00ea01a40c4809715b20fd2034c377020e01a43e4919710f101d60c580ea809b002c002846106ee0a0432586e9009a181c2b982010142177424a830702da094c0c582d907ba1db2026c04b0016001423083cf07a206542b28517006e2ad42208413004e029c1238891038603ec4fd873c8097002c00284610502192c37486b30096013403a812d0b1e145c0be89b2809b163c00580050c960a0423086c106ee05540c4812f02520fa402685650a2e102c1d3842d02f6035e1a1952c809b143c026814903d61554a5082fd0af101d62c780c304a601d412382db01f626cc23d851709fe143c0a488af22c247aa025c28100160014230864b0dd2061406b804b0b1a1acc325828108c20ddc0aa8189031616b40a693990c8a19e421d817b08fa50e2025c00b000a11840c280d70b1a1b04140864b0dd2008439f8235018a030c129824d00ea07f400381871272012c0d284c7099e16b40be8f60834b05f42d689228097012c8138fb50bb6577c808418786ee070c222814c81af1cfc2cd80d6830b0a04005800508c2192c37486b30d620c1c0e185710eda16340c5814d86ee04ee08383f50311041e9cd813b014d008e50381c8801705342d6814d020e0ddc18387670b1a0a0401180c507be05f4005818505922164314832b06421de4448954d0e360b6a0c2c3771366496427b86b303ae553423d82570f120b6a005c023029a05f4231818b020e0ddc183876702aa0b3414080c507be447c0fd873f00160be41ef83f500e20c0c0f6803d2162061c3fc82630f3a04643a0878d099656343d1826f16f10536083812d8cf60c1a083c107004602c41bb81550b3624e41668767031607740968b4315b504b60968cb1171a02349b7908901a904b617f897d16fe09bc8454107820e0a0401180c507be01c4936803d024204b436d8394825b44bc4da40d781ae4072083c6c108c60362011c02307be0ddc075858d10ae0622075c6c101b301343a8876c80470a04011818b001a1db2011c0d906ee51c409783df0b86065423180eb03ba4a54038926d007a00ec09086810046170412a81ef072903ae1bb9471032a04bc1ef80d908c603ac49c929500e249b40dd803d0b820484368825a81d70f7c93680e594123f3a06cc30706ee51c409783df0cf6118c038926d03da00f412c86d10241010636d812080471bbc0b5952f106d005e37684d4801b1d44360804d06ea0d642ba81550cf651d400b92e91d56008c006812d11c24ec402080d90b72069437a87b705ee075487140d98d02143caba86e70dc61b5423080050a42254402f805d00b21df412c82a2808304b41ba853d00b20622011c67b06b251d400b92e90ea21b0402683750e96008c2a0853d082603943c7804111c203644ec80e10522062417b82490195010605083e905de0102072c0170046104c3a886c1009a0dd433d94690262032c07289e507d103961ac94751d564ba434087510d8201343a588e101b20a444ec824905ee06940908461060503664b1802680471a041ac94750aea055433d874b0046163c4ce918107d2526c39240238cf60d64a3a8eab25d21d44360804d0f1e0d64a3a83750aea05543a5889f004606242a5918108fe039407588e127620cdc17b824921c5008e29d802307d201060b390b880471a042ba928b089211841d940178d021d44360804d020e)) (q (ReplayFast.packedGroup 6 0x4a1444e411f801a258c03681932b920fbc1e7811e832700342c5874b0ad2064a1e8c00d060e24e43b3818b004204e439f808304fa0bf639f813905fa3d8c7eb877b04ea1aaa17ec1390e82218c99e82751ea1069e01081390e7e0f92041c11901063d8a08fc00d0e9615a42c583d1023e064e33b894d12ad047e006858b0e9615a40a9868908e604ec97a854b026e10540d340618b560032009c1930efe0dcc0a9820507f20d543db94f51276246413e881b0026018402c895680c300343bf893b123253d413e87670e96054c08f8dad05e601640f98266802700341aa8061208614e44ab801305f9130e2d6800c898316bc006409784ae025c12a44b78c1a00d444d41938116181c3b5411f801a162c289811e81b3013c326400d83261dbc360800d01b112be18b8fea808b27640858045007e19b2032c065224512ae49d81d5004d129e03f807721e912862fc8a2a893f11c4282885c893b11ec407449994c2256454b4487a4660c2a23ad06b20760014831446d861648f452042218ee213445cb4125824a2882044c96901120882235c363120d119e966830288c308b45304459a7fa2ab213fc36104fd0c5e7ed80051fd90aee006818b196231045d58aff011a18041b28d2c832b030c9d5400d862e065415d850f0cf615541b2876f08c21304134837b0ff6209422c850f05760704a518599001a165a230c2bb0cf6155419d86910ede11642c281d305020dd438687c70d361cac12b92d3065605f417b445b8b020d94849929e88931f94ab38a2a886b013c23642638a0a2a7a11ac4a71e1106060c082628433159494941ad8c763de205fc2c5101a496a027c1ef0c9216ec8a281fb089217bc02790170be241c42fa802b0be640e401a80bf0f7e20147e086470c9241240fc8057205206b421a8460809f013c22486490b7645142fa802b03f617cc2f785f104321f343e081f908b63f6a10cc1fb0be619240fc81ad9f9e3f6c7d58fe106ce015c391880b1fd646c47a982cb1fea139c9d1404f8bea112401581fb0be617bc2f886470c9216ec2ec8261228a435c11a8261043206b43df8805009e3ec4814900c809f098410c81ad0f8621d43df8877100a119c814902f209a412c14e804f0d8a1f849318ef1187e3a6420c8d631579119e7e28fb91f860a7430886c51da230fca189284846b08d44088728835b116c0d695d3200d118611a86b920dd116e01a9185148a02fc7f9821920e1115e18e9200863700d418d445585fe31b21f3c61707cd11263248647241907460e88a8f14ea09ac5544445884a425211ed0a710aa08f2150cf3305424132220c34117b510fe2b58c90886f0cec2e741818302152a218c839021e25dc7954429a7ea3a3a212c33f067a2ae2210caf301e6107e61a80f5159901d603a8ab88293052456d441d9ad22332204c45f0a320e94080840b00be01bc1f4802722f201fc4d7438f87b24cd49b7838e880f0c74937425f857a097a202c37710f1100e239833087fb03a4a2643f78ac6287c85443ed87da3bd2121ca550486132c2638f6887eb264480943f180ee0fc406543f39cae050c72943f1801603221f6cef109923b1a1d0c0d105d50e76487831d10f10e2664c80b916550bae74a8e9f000a3a72171c037007619b2136c26d07160d9c820426da0f20da481f426584ca09bc1348b5884cb2e1c1328bce83a3262c5ea826d1959047e2b1847324b20bac2a5405d8c3e4c4a02acf0f0735014e27d802080a300ac0e880531f06101c1f98f7f00ba3dec0a28f0d00a2131c264811f1f1a476c7a3405180a63e0c0e884071f0a0ff47be83f31efe182c8be81d1080e3e141f98f7f0c16219c8c3839b00aa015c0288f471eee3b3489881d30f91047e0298f83098a1324171405d8b5e01740f68f771c9a07441f98f7f00ae101c7c283fd1efa177c30580531f060efc7c088671e1a20148c3880b07360b2c08f84c505c744f47a3405d83a210642038f8507fa3df41f98f7f0c16014c7c1806d03da3ddc17184c5099201747a383a122c50b8e0298f830bbe03147c680570c160e6c4098817102a43b494d886f073a201c405887109023c341658f8b0572533202ec0531f06131c264805d1f1907460298f8305c63dfc1c58f8500561b8ca6180531f060b8c7bf838b1f0a0d9c7be87e5058e00ac21288f11b3e0bd40e8802085eb162c89d41d180a63e0c1718f7f06ce3df401e81d107e10b8e8a2805f00a63e0c30f8f85000a48ac7be41d1898a014c17a8f8280bb0b8c7a3405380a61014015405380ba3dec02981ed1eed014e1c48f8507da014c7a384e51efe0da41fa4053805621840298f7d23fe3e2c01583ed098a23c46cf851303a23e3426f843108cd07461c48f850c1a0b54376873511324a6c012405380a60fb41c48f850c1a00ac1b485df1efe121c02f88f31f1a49b47c482d51cde00bc43084810a260fdc20c83170746116440486ad03a10fde2cb841d1f0e1b7c3b743f593fe3df21f6c79100550f9e01282d5249501761c48f8500ba3df41b483ed1efd01764ff8f4705f20e241f3805d03f90fc68c18f4687db017c1f392791e8d0f9e09f83031e190e2601585ab081200ac371846a83a320140e8423d8eb62ae211dc585071108e611e8239047608dc7a742399d8208e4765423d9e9a3d6411e8ec287cb172c1f2900f099e) (q (ReplayFast.packedGroup 6 0x2fc12fd28505a502fe26084c320c6417c74e802b043a07dc8098b97053a02fc61241cf8ee2129a0e1c31b06b2013c0fc8021039e0fe41ad845704e601c402d84f709f6150423c861d21ba0ab40e186d304be12d41d1826484e7115c1ad831b03f2073c0fd850d03ea013c01c8037092214d423c8273074608fc15686db09f60a6c0c6859511c21a5214dc31b03f2073c0fd850d009e05f40bf82d30e2a05142848f2c84e700dc01c84c90db63394139827519162e0c0e394470536304a0e1c02108f215041ad81f903de013c30e82d921ba0ab40e184b51021124601b831b03f207d4027811f09220ab4264c91f094f08b45cb4491823e00dc01c831b03f61434027823f055b1b6c86e423f855a08fa22bca9706b62a7c1d1c2f1038e40d21adc3f9066a27da0e1c02107f213dc369854108f20964394825f03862f2a1acc39501ae411218dc513094d073e2858fea806b010401b81ef03d210d437286db092200842648035039e062c9428071120a07d402d84570311073ea4c8259030e3bc201ac41906b60d9c0fc8feb039e0d9c0fd81ef03ea14347df802b006a17b418d906523621f3487687c10746392c8f984811d3a489c79c431b8e7e42ec16586610785073e1b3835904863dac85d83c303f607bc0fa850d1f7e00ac18d81ce8993008481786db024200dc038805b206a13247b2449187f226dc090849109ed14ce4f185028a5f32b45548ce5281a2bf2296ca01175114a61678c6c8a433f8c7dd900f1f2e3cd4828905523e642742f244b5826e0acc25a451fa1da0ee228cc3f90a82195c99084f6844308b4110429b80563ce414d90128a2b134454b45138a26145481b4509903e2fcc13485088a2f31746468ae519b2339c4cc8c248a2b0d9c8234513894e0e2c002902e8a231094a39415983360564865450f88e613fa286d013200e0d9c806450b9fc20d9c7ed4509993e0bc467244a7a06a41141b4905c801b129c006449d893a003210cc219001908f611e800c8a0f5724006440988120032281c80f00190f061e0800c89ff45c400642f585ea00321fbc3f70019041e083800c816b02d400644eda1e20032273d15700190026004800c870b0e1400644e5914e003226fc75b0019133e375800c898f24ac00644b38f5e00320b5c16b001912ae47e800c88fb42a40064465ab8e0032231d1e50019117e87a800c87f3162c00643e58a2600321e8c51900190cde28b800c866b158c00642fd8ece0032172c58d0019062e0c5800c85bf118c006429588be0032127c5a7001907a62d2800c839b15a400641a78ace00320cdc5650019064e0068987093905be19a8a7a823f234400641119a5a1ccc63f410584aa096c86b81cc81071d3c3a594ac8027003400985691276074c0ea80830c0e047c2c5810528ca17343a6816f0326144c4a681108327003400981d503a6062c041811f020a51940b7910b08f2075ca6a893b101e064c088819b11f9064e006801303a6020c08f810528ca1d342e6858b0c0e15a44a6416f801a1d342e6858b0c0e0d542b495c7129a21ca082c00d023e162c0418607002607540e9893b06aa062c08281392b8e21cc23d84f5032600340eb827d057a23dc0b7920708ca4e020c9c00d06aa571c439858b0ad217343a6894c827300342c5910b03250416006811f01061d9c00981d512760d5428981050d3253cc43981112b8d047e041801306aa047c0f3890e823f00340098083031607541aa887303a604e40eb81e728c20af423e829524c203b2082c1d704fa0af4a3081e91296003415985a90dd1020e006801303ae075413e81d312760d54102818b02a624e41838105023e15042a18337049e272423d80e908fa1d14041411f801a062c13e801303a6075449d81a70e7e0b7c006801303a6062c49d827d03aa069ca32874d0e7e162c2e68569023e13dc88581352762253208fc01303a61cfc279811f0ed5069e00683071272069c09c910b026a162c17284f5156a1dac006874b2762162c2b48a0f0cee2532172c00d0a2e460a0d3c2fd00190416006801303a60c1c49c81d703aa09f41aa8205031615a40a98325065e041417283d113b2416c255887310ca21ac3bc807f0c9e167c0d343d1801a09f449d83550316571c43982950e7a0bf6041858b09f20b7e28b80708107008417e808280cb00342c5856902a6203c032854a83271e0c27c4013898609f400683e500260d540c583f9032651840f984c700be465a0c9c3f90026064c1aa83d10d6e029416f94f087a300341fc83e50042004c1e884b31f324c8c2d78242896700340f983f907ca004c0c5806d232e131a1fcc00d12760f9400983d106aa08140c5825904ae526419495c7045207cc0fa85a5001a01640649223250a448c0a984b307f22362263c939034d0fe6010892712724cf47af43e5801a004c1e88355040a062c2b481530b160f9401c878309ee13e402f905b144e09f411490cd000e4c8c2a5912304b10f9613e800d06aa571c0c5856929324ec42c5801307a208140a9825904aa1d7c1928329144e152c02f89e287a300341aa8205031604e41fe944d04fa162c07091512b8e096412a832902dd064e006801306aa062c2b481530e9615341e8858b04fa130c08f83fd289a016c2a580e12b8e46d43af8258823f00342a683d104fa162c4b1811f15a6) (ReplayFast.packedGroup 6 0x14ec75c813f1dc108fe11f84288a77061476445399cba39640a18e628a5b1a8c79f451f8a5a33f2172d24109661a620d3c1a70e9611cc17284aa88ef4c3c2ef914710d2000428f41ad9d0e06b4028438589720e1423b94968a6f2a0408d8a4c8a3b42043198272833b2984547833d0339106e2a0841a885b07340a98b11085a460228acdef149a2c3421fcb4b11162cd216ec1cd05b90ed665a843f19450a965478a39155a2aac57386c31fca314c1da8a9f0ffa0cd42b584df00422a5c2c082a4895f161c0c38b5e8877151c2a4854108765654021851c87430e842574513900601c2286ceb1028a3b6a285c06f0c2914265c88ba1090a2ae224bc18b169911c6226842088a7103c229444796fe18c45ae420d83364a4c2238987041a1ce496b416f88e2141424b415782ae0af433f867302dd140e10e850280ab186402a40e188e60bf400f80e1025652841be82c90e41140655c8b010bc62b1225bd30d00990efe210900d077e406213cc5e104f11236780848d1d7506b673f8e851cf212dc7454025835a3ba476380251dfd13c67cf91390a7d10ce7ba84a10459029e2198c7c807f00fcadd80a685cb17e417281550a9610e45b64185830a05140a18eac804b177c012436986d23a6226acb71188630bc31e8c1889971304264c4c306350da674f83691d2912d601080d70841129e00690a489270e0c85987f28923066c09b841115ed05860c58a97191a05846df87fb213e124459b940108411246646818b02c236fc3fd8a97166a118684f85b10841115e0e18420886f0c0421b41cf8996073a228c4c11f9d110656d8cb112ee4eda21accb3019e3262218c4dd0455109e5d6808d1601108664c82fd1a02108457685611a060d9454d883d17361da461782870506319c4bd889688430bf46808c990682340c0c58b3b05a2319c54d890d17de109c67780b50841109e64c8d0303162cec17e8d01121a2fbc1a082d118ce146c210c631185d107e0e38d11173e0f7454f888b19b1106e23c84b487f30734890425b90f2096c978832107db02ac23243eb85f207b4a54870c806700cc1adc3e506b509b6116826c87972e5c1d6842880cf0fe4033426d85f609b21e1c21d023d0efe2288ede87732bc46508d11173e336446a8bf485c702b4171829304ca210a171ca89152e298453a8aa111aa28da131c2630a290a761718f7504c60a721dbc28316190eb64638b8c871724e4218438786022b2a1b3cebd1dca05147814317969e161c68242f78ac2157457442f1875a20ec1dc42e385c60fbc1e580d107d90b8e1f78a5685bf0d8c5ab42d9867e0d0457f409f8b02027c3e342a588360a9214ec22d05390ae648f8460855b066c223429d8ee2298214dcb3b162a2d34134844084f306c489c83be804b182431a919d004909ce172818881ef107c14c80f7084109b62148b968357195434b401d8602007208bc3a708c5014e2618f38800b00142619054800b14041ca8279022e001482c805304d90016280838b000a40cc029c03d00a601c208bc29b04f2140402f8ab506b649b4038830300760a7415c814504e607dc0d588030982045a0d5c29b04f2140455a805f06060ae40a082d909d6051413981f724da0a74038803b001e0d6c1fc930d055a1d2c0d3854b0356045c34680288357109c0d542d99ee600147b342ad8a022ad413c805f06060ae40a2827303ee49b414e807100760d6c15681cd0b2a451498a870305be045e08b802a855b197c156427384f209cc0029026855b0be415642b99e86001479842ad838e2bc46898d110f9e0f7214ecea9000a3a5a14dc395004109e628081fb072a13c413c805380b6014a13cc071060600f413983672022051479b4273a016050c0a28f67252a3cc212fccb31d4e2caa11bd4c907d608da122c425293d08dea6486d905e508762399592842f2f1c5bf8c67106a3202109c245088d073e37683e683673cb40028f3a81b308dc13c405da9e6138c09a4029898600a40d985ef055a017427d84c102d6197402d827300e1017601481b30fca17bc15686db0982130c21a80d903ea07ec0108621139a07e401582430eba016c8aa9295078649b412c8729058a285c1ca81cf176500a67cc80290eba017412784c3133e481c8a289cd0dc255344bf84730a1e1f5415c81fc805300a42dd9144822f071c18b8217173d041e17c81fc818f2b14600838717e900a602f920720fe1304127805d00520bf436886e100be3e640388303018e165498a9144818f06348a2805f14be0c0c9368629109e031c2d19469060d031e063926d020d031e08b80c700e249b417181830606297c17b85a3060d041e487831d15b100a6899805d0982130c0144039892640d2014c05f043a1a3c3498357020e01c423a8029007600e4109802a843b17148a242138426419479c90350dda124c26a4213838e17a4002903d002e3cb20e7c4c1098606cc2f786db26520ab406c821320ca3a744e687510eba418c37687e503f607d481a850d005600bc178829d0e1d06ce26084c3133e0c6a05fc4c1098602fc26883c70fca00cc01e8481076e17642fe84d1007a41748228e9d20be00ac305821d036608b412f8a608367087483181f7202606cc14e87c50f82223443485b30cc618d205fc0bf03f2130c0fa81ce817f2a5c26084c306360f1c01e83b70bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x17e4205405f83d200140379469261a130c12784c125122244285805f224e0cac190820f064e0ccc0c086bf08e616ec1dd850680bf130c002841524e20f3c35f405b800a01bc0c6946905fa13041bb849504164bc44d7825510a207b40f3805901ca0eb4260891e80b329840ee82fa80831d2c45f403da88e06d4133403b800a192c08381b5127100ce0f488aa80530dd4139401988aa328200bc28105062cac5868b150afa2d2a002c4c3000a063401d83750032005c2a08041097601c200bc019000a06340e683750a3a07a400c84c1066a4c344628005031a0dd400b804124da01c4019803d09da00a2020c05900b609ca019c03309820ae43a181f5078e132201dc01900760d6c39f403b80320d6c26084c3004200ec7cc82428077005c02584b5098200140c6817f0a3a413a00cc01700322a7a00bc2fd0986130400b835b004200ec5058359084100ee1ad8021072a130c01984c105a60d6c0108395098600cc2608059250a0c0c01e803b216200a41104017802e00140c6817d098600cc2608059250a49b401e803b008213246d584a5005213b4319913325ad005e0f48005031a130c01980190982017c0c4831d064e0ddc233801702c24b2c1328f1f1ea605041694161806613040fa84dd03e60e8409f4017806624144e88a0b0d0a10c400b405f800a130c01984c10d82119c02d918324da00f401d8041074213241eb8ef71d6e3bfc1698d611dd1010693684c300661b6c02081b30a26107a002c2fd02c2006400281c31a2600640c58005167e0d8c02f86db05fa11843fd87ff1b7e00640c58005167e00cc6888b9f186624340da936d17e9070e00c80051941017e00c818b000a2cfc019805f094a1a6c00c86c11a2648cc05c84a280bf00140e184c1000a130c0148685031600cc00c831b1416017c1d084ed2246170c1328ed8838700f4943403380320a04019818d000a070c59f82610d820bf40b0934f0945070e59f836306d9014e141826105760442019c1e905021304019802109861b9402984cb102200f48c1818904860dd439f40539f3200ce0c58283120a00ca01ac7fb0ffa42643cd9413155e514c51e4033831600cc14184c109861b8437282eb02422962019cab5084200d40198421006a130c0f4819b03160a044fb84671a6a07dc0f888110dae0b1410083be806b062c260803502421b7426440358506006426081c307ca07e41b48293153d00760f484c1096e139a00cc053003a006426084c3006a115a0d9c4c10db60882029c0190c82451201cc4c1082219c4156401d89020b1c00cc1e9003a1204233803909ba34d455a803d2306490c03892850b7616f400c818d09b609cc35f83752ac20c1c49c83be80730074240846700a60bf401c8481098255348a284c88073071c26084c3007211d2029c4c10366014a00ec2fd040600740fd8161196632c42ac83a3171a0d2c0c5842107124e4c9a787b90f6a086c9f243a383160d541d18c8d0c0e1f7a1c7d455071d0f2e0fb83ea871704841e5431f860e0e2a022c31f008908860908220844f150c11342138336084a1bec33506f912a619a84a88a7b0cdc4df4535852a15aa1e0c373078109fe19d827e88931304224417b8a8605ea168c4c105a10dae140836a837f066c57b404f809e06fa02ac05700a90efe26083be808313040204193803e064a154c4c1270107361f282a882e307340b8414d866e0532290c3371181143e32593d88a0f0cdc31f431b88160c6a0cac3770329040e1e8810289a3199400244bb866a12ea080c3d10201133e1e890fe8973066c2ce44a589821ba2251c42119d9126e2108cfc846b1bcc11a447187ca143a223c3e50a0d1006342846287ab0cd425c42278a8a089a155c301055505ee29a817a85a31894427422583361b2a101c161040609bc13481c7003a07ec200822506a20e8c1ea898d175a2eac1a082d1088d0f56673834119d22fa4168863118b908965b880131775080e00e81fb02c24d3c210401d83f600140c58b3f038e0f542008b1906a20e8c59a81610316001459f8225161a0e5c40087990ffa20c41378b0f038e11c41cc84a308ca03bc6e5849b05f22dac00e828b040511c60b0818b000a2cfc1128b0d072e20043cc87fd214e09bc23884a3810a036a238c18b0982048432f87f316950896002818b167e1304141835507462cd4481952509ba08921d1c0050982106426783a287ab062c59543a389860e8a1b8d2e7084107ee0c581fb06e22caa1e0c1d306a20e7c182828b0aa250244c3437183160b7a0fdc37106c632ca0f7c1ef06e20d8c54941ef948e0d94527416183de058455641ef831629320b0c005008611c453a40bf81162982021c589153e2a3c5558bdd068229f434589f8800b130c260835b004212d41ca9045000a0d6c55a8f99002f130401a831a800b0d6c0108395096a130401480051f320c6c05f86d30dca07d40f781fb02ce40c425f90bb0a410016021835b005200841ca8481094a128c1e083c7096a1304ad385bb0b7e0f540158f35000a005c829404386b600a4010839502c2010c0148021072a0f0655a80be82c3130427f810902ce13440b08c248087059c02183c0887f10fc595453b8602310228dc51b12262cfa089cd130d862c02068c6a30cc6223c06892a70612044a0c2cecb1e06050475e413f830a) (ReplayFast.packedGroup 6 0x17e4005818b261a130c1279261008e05a4004803900ae0eec215804d079e017c27d872b030e13042368ed880af07a42fc930d049e0bf400283a508e609da01cc1e9000a192c25285f9049e143c114840307750026002864b006e1a6c252800b007207a4003804703164c34002864b25e654dc00482b71eea008c3ef83cf077e079c317873905fe085a01bc00b0316131400284c100da00dc02b81f303ce01a41f78049017a0b749c780ab1eea08643ef86d1077e3bcc76b82ff00a902f60f48007261a093c21d899d0a960fa42398f748157062c0c3406980ae07cc01b800500da01bc005818b030e130400285070016062c055926100d102ae05e86bf0b7a195c32c81c5224e0b72034c1e9000a192c26184c10816141c986824f06ce04fc35f84eb2601015e0f48037000a01bc005818b0986093c02b83cf07de01a406c9261015601ec07081871aca13ac0c240e183d2036401b800b000a015c1e7818b24c24c3412786bf260213ac0c380e1090e2902070c4c31d863b6c0a08eb081b307a4005800500ae0f3c0c5824f01b21afc3a786570cb22674893850a81b3061c05ec4c11df502a6261813514064b5a034c1e9000a01b4037930d0986093c325801d0826104435f84a50392175c12482dd0fd1015e0f48037000a01b4037800b098a130c32584c10816017c27b844709f612742a0847900620fa40df86050c4618ac01580691302015c1cd881725361ca48144069800a192c36090571de63fa47de80d91d35017e0f480050c96130c260840b00da01bc986824f00be0e941d380690256261c8ed824907d2086424886d113d901a60f4800500da01bc0c584c305fa192c09a83fd03c6007c27a81fd290e110c183405f800a192c26184c1081601b4037818b006205ac8ed9433026a442c1839595096500de0f4800500da01bc005818b261a093c2608355004a00dc117826701d2039c095833106f208ac0c086d100b627541f78e20806f07a4012800b06aa0014036806f03164c34261824f05fa192c26086c1000e06d40f381b9006a10342a08039081600dc1de86992a7253fc24084d109fe13840c0910b06ba0b2c02f80bd1dde3b5c78284771e05017e2c2885b116e1e1c0c3845c807307a4127800b000a01bc0368007006a15040da81f3004a0d5498684c307de49c417380391eea060407082e8807307a4005930d014a04cc21c8038804b07a4002806d00de002c261824f05fa009400381b5037200d42a092d723aa508401bc541098600141ea8037014a100201bc1e9049e00143258209006e007c4a692cf0cae129201bc35510e62194232403583d226744e4402583d20d54002806d00de130c127822f04ce007c23d849d06620f3c11592cf02ad002e0f48005031a00d401b842128d24c3412782fd00da009400580ad015253a4103807b00be0ddc2028965059a1a6c2a589390bf61b242398339063e1c3428b8d2d00d21a1c640405f83d200d42608005006e002c054807b00da00941f7818d084251a4986824f006211cc0b5854b2512275470b40318776537c224400b800a01b401283ef031a130c260864b006a00dc210946905fa002c1d2843d0562129434d8533251247bc0bf8129048e489c08f83fb00f211bc1138299006203ac02f8fcf02ca02ec5ae8bf5158a316c5ea416589861432075c4c305fa001426081dd054900c60b080050c96129434d82fd05f207cc018830b00be16143b2870d14c2426451a8593152100c6002864b0982014407580311fda001436082790c1618347d440eb898600143258f251e223c9c7908f231e3a179c062405f82c20c2c1328ab30e9216143b280f502c90096002818d0982192c01a9469049e141c012800b003a10bc20886bf094900960f480050c96130c260840b0a0e00d401b818d28d24c3412780ad0152081c03d805b0a9613ac23c80330a7a443c4c281e9000a192c26184c1081600d401b80a900f64c3412780ad00b6152c27584ef031a51a4360828912720c1c00d84e5004a3ec202dc0050e9a14f447b403583d20634a3484c3049e0bf400284c100de01b401a839101d6016c2008331218a24e418380e5152e1bbc21484ff0ce62534085405b83d200140c6806d00de00d407584c305fa0fbc27a84f702520fec1198433218a042c1be403583d20634a34930d0986093c17e800500de01b402d805f006a0fbc1d280390da210ac026954d038646fc0e383bf060e07cc0e6917b0a050736ab09557224e12520e3c1e9000a01bc0c69469261a093c32582f91272041c003854b133a087428582c31f29070e002806f031a51a4261864b11220f0c317850b03da079c7ca83bf0b8224e201cc4c3000a192c26084a5055a4a24938403583d2017c01c8005031a51a402d82b100de108403684c30982141c231845f0d7e443c32f8541082612541238027064a13e4076872b01de01c476982390366050c01a41b394722b6c05d8500806b058417e83c5018e0dfc1f18035031302345d540c785fa2a445c792e7196901c617e8ac5078a300202fc05b000a0634036946909860bf4325805f094a4c54992910f0e7a22442858071224e150420a84a9018d058617e958d07c2109456e40c7800a192c252865f09821ca417e80c680e307a498684c3049e001432584c106560c9c1908333041e09cc0c0813709d6)) (q (ReplayFast.packedGroup 6 0x102a027c0050c96130410c81bf0da22552026c99710720004008801f001e042c03b84c305fa0014260830f01ee222c01880750a7a08b40f9823e809307a40c580010012004400f800f030605f41cf810b00ee002c98684c3049e0bf4002854b09ee13e43a683c907220f3c1fb81bf14b20b8c6a28d2f091e3532008c0350195002e01a807f019500260008035001601fc0088009004d00460f4800b0a8e150420681d306e60004058803509860bf4002864b098200440c9894102560a441de83cf01de13e41cf91d10842448c0d7872b0e6e0be40c584190392104409b810f094a045c240869b049a02144ec833900922c0429a815d076a31143d583e30fd60c4c05940498b0a16dc3b0400b83d2074c1b98001016200d4261824f05fa0014325800b003e00440c98941133a0f3c0778333000e0d0c21080c904ae0fbc0c5869b0da2007402d86032372058437f80dd14c22ae45cb93b7137616145d7400b83d2074c1b98001006a4c34261824f000a192c2608009004e0b6c03b820b031a095c34d86d10d6600e447c82190016102c011800703e6152c27784eb2581008e0f4930d0986093c17e80050c96130430181fd04420b9424084730a9603745cb87271c0a22c4015400b800201dc2608219059602c426282fd000a192c01b85fd1eea0fbc0fe83052446247c015800b054201540448fc480172c1c9198b74801301bc002400183d200d498684c3049e001432584c100120004005837303a6439c19583330416152c4ce817b1372009a005c1e900122ddc01186d1000200e4005818b006a0014501806f009204d44e480270e224984518804d03e607b402180570986130475b8ec702823bd2026c4c3027e016426184c107e901260f4800509860124037824f000200245bb801d00461b4401c8a030016062c01a801f08f6267427c832311ee442c1f6404983d200245bb80230da2000401c80051406130c024847b07de13d2024c00916ee0014005818b006a130c1f7806680870bf4021403983d24c34127841b0e0900de0f4930d049e00141d584730e090006002803707de07a42618541007200d4005818b0012008c3588547049e00044a6813509f202a415986f907be1b4447c841701021d7c01b83bd081a108434d84ab0092013417c819d009e161c05c84d306a5013e17e843f16190136368930d000a192c26081fd04da09448a9893880931304210818b05fa07cc1c58049009a039405c8b6b03bd013626081dd08522a5a024c2fd0092010e52680431559012626182fd0982039421f83f3246628040488c90807307a42a385410012008c35886d100164c3412782fd000a192c1e0837303a6439c203832b04160604204869909c60acc1d38603009e07cc4c38236806f07a42a385410012002c26180050c961304205927109ee00dc1e089190092476a01bc1e90a8e002401186b116ee002c0c580350986093c000894d00cd00d6036800480030014325800900161024a5786070a82103401186d10d3610840c584c305fa130401a8407006e102c231806f0a160ef49308039089603b408a84f30002041caaf86ff009a015c02e805f0a46161418b8b2313ce2cba02fc05d167e117441487870f4a051c0a58489090621045a6870d165501762c3817680af001432581fd08420bf405c8389169a2c3c1e540018016062c00480050c96102401186d108c6498420c81f300ae000402cc42103ba02e45b583888003130c002864b00023bb476a8f07091a14a2000c4c3000a1b04987886910ce43b440280011dd6051475a40018986001426085df1dea05141d98eaf1d7e00048d840578986001432586c100ae3b747708ee31d66358477340578986001432584c11f6213942289007095a404a026c459149900e626082fd060e24e434c8089203500de002864b1f1e0ea41d382dd038a53c201ac0050c961024a5786070a8e1b4417e84c104a2092c4e3830712721a6401a8f8f0092039402c40358496094436880050c96118c0f3850b02da180ca7682b28047002400582fd000a192c26084a525a609640ea81ed0046175c01a94af08120b7449c869901ca25a480d403583d219542a3818b049e00d44a680a88047002412c84c1000a192c261800b094a008c0f381ed00de102c0ea92d316ee062c986824f05fa1b0400e803724c205b4238825b064a0ca415f84ef12721a640448f2b205a40848128d61201100de0f48005098601bc9698b7703160bf4388839d0a160b74992847b0e7a04e41fc402383d22ddc986824f0bf20d0c01180350a9611cc23c83bb273a0dac023831d08c900d617e85d703560096292801280131084005818b098200240c3805f1db100260f480050982192c261800900de102c28381b7006e1a6c252800b03164c3412783550a1e19cc29e802500b62534279944d10e6099c119805d0f6e11940d481b50dfe0d7407787df05562c645418bba8013001432580370d361294005818b0986093c17e84c10bf200240c3803900ae0f3c4dc8ed900da017c287804d0069017e3ef8a41061611345ae8a0114e9015e0f480370d36001432584a50bf2002c0c5818700720024986824f05fa1304011804d0a9611cc23c939d162212cc0448efc809b17e42eb92cf0356081c2b74039800a13041a189d5079e3572004c1e9000a192c01b869b094a) (q (ReplayFast.packedGroup 6 0x4dbc0cf93df0cbe1e9c64684a5213214d434d91cf12ee1d844b68c4c80132f5459582810002008405c8cb3024648cc626869b06e6074ca534001801200040058cb280030024000828117a9002e004800105062e34210800925ce2a3a004c42100020024140828305fa30045d588351a590026000828104c20d040048afb07021fec84f842105022bec0c3800b27261bf2005c28104c20edc5a6823b16290026005800905f20d040008281050609840c5800f084200640089469056224e41c0946f0ff61ff437f90990f361f5c00d8085007e41cc1628ab9043e2b1200dc00500020a040089469056210840c586e1006a130c260846304320ea42258027092a224418e872b24aa504c580401180021b8414080350982007a007c18b0016002417c800105020a0c26182fd015a0bfc1dc8a59003651a40988375016200444ef800f0842043428080f50a71006e1418a590502098400e400b80120004140828304c2006c0c5800d05fe2964005801d856231740498ad6801707a4000828303160034056847305024c34261824f28d204c400583db1a8a050c698401b80120be41a0800105020a0c130803505fa063457d801d07021ff417f8301214e085c37d8109271e0a2c1a88471017a0afa004c0010036002200ec0010dc200d40028101129d00262108261050212bc004401b800210843708281006a13040c5801d001a006ca34801fa48a0864008401d831600042108261070620043cc87fd214e1e6c14182fd0932007400d946901622964069401d8002108413083830ffa0a0414184df047a2ae42348abe80370a04158811304c20e0c3fe90a7068200643ab879b0ff6426414082830d82161412280732452183c3548a750dda2b141c786531279006614082830ac2156455c8ac1106a2bd2006c6e10506001426393c508264ce2004c29b1499000600080090f9207a400c818b001a11cc0048001098600142238a3110fa019200cc1e9001a11cc0048001261a00140c6817d088e28c41e7887d29aa1cf41ed94930b9a542a006c009000200d4261824f000a1f2400c83f1003e006c1e783ef003a003423184a725ae142c32f81c903161be495180ef05fa00b4011897d078a2d0a011c02d0056008a016c2fd15b60f14658402b85fa00ac57f8d11197234b2015c3c515722bc4137849280470bf45408aab151e0f4c51c401b83d20014037801f000200d4004801907e21f2421080b109860bf43258533093a26cc27d84a5004e1814aa6862b0e56197c03e802311d207f400d818d02e212cc1ae80ef005a00ac64082ff196500b6210923d005a2dac595401b8986062c061810d056200bca098031116607743cd801b075a2acc9ac8264805f130c185801a8047001432584a50cbe01bc3e484210162130c17c830703e60a6401780cd03160434018830b0046210a018c1610b0a1f1c0a48071018e0f140d9402f83e60c1c17c8421032a529c1ae956101de00ae015802d85fa2d345958585161e1f1a015c175247a046c6404023800a192c25286c100a200b413c90ee803f0064000803500120fc43e484c3000a143c2008a8d0a65006600480010f921084058803509860bf400284c1003e00640089509019a533c4e9807700fa062c0188059021a0f3c0118037218a00ec18384290a2d008e26182fd05c62964421830b004622cc3ca922901aa29d2011c16105fa1e6c853945d1566126200cc1e90002007c00487c9084200d426284c3049e001401586d10d661ac412985330072016450184f900de11bc2a1847b128e0634a4c88f9004606f412e81f3003100ae0f4800500ae0f3c32584a50002007c00487c90842131426182fd098201bc1f7803723864c94905873d09f211bc23d82db031a00bca53831d08ca1e0c14c801903e600ac142906280570bf4002864b094a482c26086c1008600ac0248fc71d4a286c83640498986130437680491f7e355c7db4049800a192c26086c107ce185c73684f11ed9010e26180050c961b040d68051005a17ac0d887bf0f824924434930f1ffe3d5c8008ff71f5e184c16a85c8805f07a4002806f0002130c00487c909f211ec16d846f2386108426281ed0033010c00c802f0091006617e8ac9075a006421f81510b0e0d4c50087bd0a623232017c4c3000a192c2609013200e139474785df091600bc17840498982406a01bc1e9261a093c15e805b2a59007e002864b130628142524009806e0004004800b0022003c03b804903b6013c00f803522620334018818b00ba11e4274804d14b20af425e822d03ca2b0a026c009000200440078037001601dc02481db009e00c402e84e908f2007c066818b021a44c426181ed23da013429c405d83d200040048011003e00dc00780cd03160434898800b00ee01240ed804f261a130c127854b09f20cbc191874d000e0e4417082bf009a296429c403783d20004004800b0022003c03b804903b6013c986824f000a192c23980370a96016c255862701061292027c1e9261a130c1278005049206fa024c001001203340008009002201f403b801f001e002c98684c3049e0bf40c5817d03060e7c08580490a8611cc23c8699009e013401884ef05e6030402c81f304520b8c52c8c211cce396473181cf1cc901661f780048063130c002864b098200c420540578986001432584c10892) (ReplayFast.packedGroup 6 0x1bc0ec800103a60bb4105890a803300440da800b000e003c0048b01050e4cbc44b8c80801b001c007800903962ab2005c007001e0a0c140800b001a0bdc00a400d80160a041418007001e0024006842100320056846800880170a0413080070012003c1a080010042062c57d83810ff6427c9a68b4c800f00240078341000200842c083650016062c0038261050251cc3fd909f21324d341ff8764800f00440058015002e000426182fd000a192c260806d003a0f3400f840b000e104c16890fc800f07a400d801f0002002c0c58015003a46dc008810902ce03fc00b83510012003c1a08021261a130c12782fd098213b4196851505820bfc00381e70a9611fc959932505e6098c5bf888b18b9006e00f8011000a002c00e81090002130c17e864b0982006a00fc1e90002002c0c58015003a46dc008800500da0f34084816701fe0d44986824f05fa0fbc0119481003d008e000802109860014260807f0826128414e401f83d20004010930d0986093c260832d0582001c2a592b304850076008800b002a0074164835108ca005c0c58009001e0d04000802105fa0014036850b07d201ec28a82ff003e008c9468b7f18ba222c0ee402383d24c3400084c305fa001432584c10962102c1689398803f07a4164930d049e152c000832d2ac611fa00ec1e906a2119400b800109860bf4002864b098256540818887085a006eaa69398802f001414181b500de01b44ba8266802b002c0c580110012003c1a0800100420be41828def013d002e00483650022003c002864b0016005434d801b002e0a0c252865f18a60be420e401b801e002c2b0818d0012000401083650b02004426180050c96130416b819f107a426454b91cf0ec614d4540872b153e0c141ba914d093e076c1cc9398802f003c2b080090682000401085810022130c002895301362dfc00b935b02c62e7c29a9086802f29840048365000200842c0800f0f4e1e6c84c87fd0ec64e3439587da802b003c005856100120d04000802106ca160400884c3000a1d9445990990f36429c16b935b28a6058c1ec933501de1bfc32f937514b214d45cf400b831a00240078341000200841b2858100224c3451c800b0eca136445d82ff0f162b5c9c6839706ea2b141668ab88017001434d800b0cbe0aa456286ad0841002e51c818d00120d94007930d002e0054572888b0aba2ae4424826900162b1200bc00f0012001432584a5003a098414f8af0802b28e40c6800906ca003c1a080010042130c002864b09821a1455c826f08b6212439587170ab20c141ba8af1229a0e941478ffb08150046004800f0682000401084c3049e001400a8365002e004426c837f0d361ff4853801b0ee6272c578801d0cbe462c38f86ff15ca0e941c2401d801e0024002864b055212945628283001a2ae42be8ae480370024007834106ca0dfc3fe90a70f36000401085810f8e1cb439784d90d822b2c53e89890f9e19441c74011802e0024007801506ca06ec180838712721584210883d03822dc40088bba802f002400783410002008400a818b002e06ec18089391632243408e8bbb27fa0a0435e40178316002400783410002008400a8365000a192c6f784d906fe2c6434d87fd0a36429c00b8b3508120ffa00bc00f00120bf4002864b002e1c7c32f84a4802b002400783410002008400d8def092e005200dc4230011005600a800f098600145808c4329c614d46894015801e002417e82f7003a300c00a8ce916022ab44458345175a0d7c00d401d801e00241b0801d0ed22c0200ec00918522b3c1888a7e8037022c6404015801e002417e8c29159e29fc51281e106be022c608400f85fa34b400a80090002008417e80050b020d945558c410a76244c6df833b16961ff43e3949f03161e6c029869b15fe003c2878189127d005617e8d2d0012007419f800100420bf42c0801512fa04443e3401580120d9400e8001004216040ad818d0036005419f82fd000a192c1828375003e2eac1cb826f107a1fec22d855b21321cac6888765229a0034147869b03b60724252401f83d20a2c18281d900020014141925b0726143c3428319046a3b3c47b8159069d007617e8aab003a0024000802105fa001457f818b1696118409187fb18fe1ffc1828bab05060e4c03680ff0079007617e8d2c8037002417e833f002a003c3d3879b21321ff4a0d89a71a5a0024000802105fa16041b28763180225b463f401585fa2aaa007c00905fa50146734009801e0a0c004800100420bf4002864b196632c4547836f003632342ae801d15b6062c12f8b2b0f6a02dc09190a72466313434d84a50cbe1d643a983470dfe30641828014803b00040108581000a192c1a6934103461e9c32f9099254a129200dc009000a32cc1b780010042160417e8cb1001e0a0c261850f0d361d9445988b90f361eec12f818b15b6514c29a8148801f00245c68cb306e22a3a004ca8f17aa0024007401183d20814140800109860bf4002864b09820dcc0e9808b283a025c303840b031a0e9408780a0801f0a0400084c305fa001432584c1171a08140078c4d06e6074c045941d012e181c60c840b15b603cc1d28440801f32cc0008021261a048c07c8b2b1832002e1bb82cc801310840048bd503160004010857f09860bf4002864b05022b6c6598cb10fc6)))) (q (q (ReplayFast.packedGroup 6 0x15c6814017804a009c01780131642420c3fd909914262d32009c025004e00bc00b8b3500262d2c16f85d08027005c59a807d1562004c0a980250e960b7c5a6804f161a36bc58a8077167501f6013802505be01c200bc02506c6020c027802700fa004c0c680171756022c60088cf1a01020e013831519d1004e0128027005e02bc0098c2506764c143fd909f01063352009c025015e0d8c013807100262c0403f8aec802702840578025002602f46218c0304fe340a05ec02700be01fc5f740af804a009c0178b1906762d3484a8b3a814300940508b35161a0b7c02740a1804a02bc5cb80a119a902be0128363009e2eb40128363009e009c03f8b9a809f009c012802f2b8a013c011c8010f3200f200bc027004a005c01082df0e9600bc1e080031a06017c5f740178e96047400b80af00460094ad687b51062009c08e858308d602fc68980bd175902fe01295ad0f6a20c4013811d0b0611ac318805f16ba2fd405ec5570279008e0138ce90c62008a00bc027004a244c2c18c4308d6017c5b88017177502ee3a58028800300040d34003a69e000a053c001014d02e60008212816f000429740b580021462059c001020902b600088628157000409640a98692000a052c7a9000502865008002813f0a9c001409d83d20cc204cc70b0005025e0008224812700040924091800600040cc408f91ce000a046c9a1000502260f4899c810f53bc0014083a802000a040c1e909b501fe454800280fb264c001407b9042000a03bce51000501d6188800280e7389c001407181fa000a036ca25000501a641e800280cf033c00140658482000a031d4570005017ea1f800280bb4b54001405ba146000a02cc08d0005015e05c800280a7000486c40518176000a027c091000501360478002809700046944049800231f2021c0011a4d00fe0008a14807b036c001403b8002343201cc001195900de0008c3e806b07a42a5403380022ea2018c00115f900be13a8002805b000435d402b80023392014c0010ed5009e0018001004a2d2424d851f1a5211345ff81730cd100960008cad165610d40014023800633a4a1f8be8802f054c00b401f80061a8c2c2840f01a2209a00ec00315da2b947288ac48037000c5768adb16020d9484a925d061a22dc3ee824104fa2b1200cc003011a109c5cd84451719002e001833f114a1ea2002c001000634340978afd195a503c5ff4003951e0004001801b153e006453e818b1472002ca5b865f02aa2ab41b2874b000a2a5c554818f14c200745408daf03a24a9c54d401d8006006c54f801914fa062c51c8005152e157c005871d155a0bfc1c687a10ff603bc84c847d013100660018aad06ca001454b818b103228e2001c001155a2aa452680190b1228e419f88a114ea001454b818f14c253dc0008a4d0032001454b8aa914722ab40ee800280332ab400d8a9f0016006453e8777015e2a940918a8080372a6c000801d000a2a5c554801b155a00045548a4d003e018ca7b8536803f00040028a97155229344678a74803b062c54d800115522ab48ee88b30f361a7a00dcaad257a2982005c00115560d045548005152e3874456878b0016506c0438a4d150229d472180be801700045548005152e2aac331801b27e6002c843401b831628e200cc33b0169005e6d78012802b000432b86b4802300040e84005800a2ab2007c3a5052a1d2ca49852112420bd2006c38d01361ff42c084df00410016000876b0002004400784c3151e2aa454d86a30c7a001414a818b074a298409d85b504f61a340518463097226dc0d084cf0216217c0f58297029a190c35d9509154a1b341088029037604640fb902a800b00040088a9b15522a3c31e91dd116e1e1c45a87850b0a1a8c3a58155001e003405880010022003c53085b50d1a027426080a3000a00cc01486bb12720c1c80c4005822a091c1778aa500960012006c365001a1d54010840d05e900460c681ef00222a745278587002a00045548a8f001e4dc453282710b0e23b454280af0ed500560008153151e2aa453f801504e209ac532801314ed00560f48001151e003c261837b086e1fec010909f08e645dc0bc8a85022a481439c87370ed61d2c1d7888905e90046000800f151e2aa400a8011067a18f452480b514f100460008017002606940088301145e290a00bc215147e02d45294015951e4dc400a400f801e2ab4547801580022aa4530863d153500460008aa90022162415a949f0676299a008ca4914860cec386400f8002003c5568011034a29340c39232802306340528024801f2a6c0008a8f03162aa455691dd11661e6c3cf8a8e801b035c8ee86a3116e1e1c151400b80022aa49f99335078a021445680f30f1629f4043852514e900262608358800f0f4429a400581ae20b426b4001801200040108011000e00140c5800d001e005c005826f05be26b45a6400f800a062c0038009001e0d04000802105f237bc5a6400d800e2ab2002c0050032001c004800b04de2ab2005c007175900160028001002a1cfc00e8019001a002c003800f001200842618ffd0e2e012c2b0853500360be432985088037005400e800b000e002426181271fa1005600c818d0016001c008800f060a0a2c00d8b010ac2005200ec019001a001c00780010042130c00285051a2614d4580401b800a) (ReplayFast.packedGroup 5 0x234207807b012a32c45c6874b013a00d465986a300e62f54260806f04fa004475194e915a1004614b837700a602d44c180e30fed00360018001031613041ad814907ba130c2338f388017256c0238502801315843a3814f01ea236c206801b02dd001600b80208003000c0c5800109362bb4017833f000a2e6c02c8d03004651ca002c0090006062c0008aed067e126c017800507021ff43cd945f19de340c0068d0106ae09ec2da86ff185e03cc49f82ab001602140d486b717dd00360008d030006062c576849b005e0cfc00283810ffa1e6ca2f8cef13d21dcc0068c2f050e319a002c00100090026001800103162bb424d8cd500e200161b28d028003000c0c580130012012c1b2801d00861d2c0008005005602dc0368011014e174c055400180960074021836500060cfc0c580910066144402c80690ff61ff431c855b21321f5c01b803b282652dc38e865f0002088c05681ff00810016004801300960074021858506ca0cfc346827b06ae1bfc00280ab006e527c079893f0556024c04281a9046100163a58003031605542da803b000a1b0c6d780a6803b16141b2803f0ac21dcc04d8069006e0124143803280370e6427340098052000c0c5801b00260cfc043802f0012006431c84d5003a03bc07a8d13296e1c7400084c3004212fc1d28016803b0cfc04c40098006006c009833f010e00bc346827b0986130437f801d18860c040798639090a06440428d131902048438c80a306ea08341d280210a3a002200ec3570d1a16d4689855b01ea02940da94611805006e009833f010e00bc0018ce900e201ec04a8075009a0d7c6968bad180618e464082050082310a009c003031600c4017801b0006062c1c382ff15ae0a2c58080030316004c5728031005e007c00e8445052e2bfa009c003031600c4017801301620144562802505fe2b5c580891908890096001818b006200bc00dc3830ff642648ee8b008027000c0c5803100260b640438b008027000c0c58031005e1d2c580909525521614222830d0676197c047801b04f62b2c56282af1201000e0c68013004e0094014800316762d34017909523ba18f418688b7161a1f742a680651629000e0148013004e015c001805f00ce013c2a68bee800700941b18027005e000a02bc02506c6009c01780570007000c6814057822a00a40098025004e00bc02f858900ce2fbc2a6806b1736319c19e819700b60be4058949f0f8e1a6c39594ca809f009c012858900ce11ac5cd4017898a3e640044013804a009c0178013002e013c62e828d00ae3352027c027002e004c0278c8100fe319a027c027002e0094017828d00d6)) (q (ReplayFast.packedGroup 4 0x9f41028297136e0114267400f800600040068c8d001632640c58adb00ba484c5c68c19001e130c2da8005000e32c2007c00300020034646800b0042062c56d81491942514c53484fd19610036001800b0042062c0008adb029e326401c855f00f632c4659800d001e1e9c40e953b013e1f2c60c400f8d461d24207857f2132209441f90d3099a114a006c0030002062c56d8c9919661d242af800b0042053c0a48ca101be018a005c003000232640c58adb0072003c0a4800b191a02540318b8d0f4e42644128cb30cd61614a1b80f11899002e01480030316003419b80bb052a000456d800f1942156c0a484c5193200e465987490b0a0044005852d1e7200b41bb80130b8a186c1e786230a42075c79d806f1e6622447a08f150a160b6c02a80c5135e01e405982cf0bb64e740fb901680270a54016819b029e05542958097002a02e41d48089006a021404082db08de13ac0af8eb71e66113c3d3400b852a066c08788d7001614ac09b8411097202248d2400b866e0f3c00585208023000c0008c990072003414a8cb30d46062c05d819b001e052456d81550b8e173402984790a5a00d408780fb0d1a175c04880191d45003e00680030316000456d815500220ec40078cb0802311cc19a800d066e000c0008c990072062c56d8155191a) (q (ReplayFast.packedGroup 3 0x1e640048ca1098600140038cb1002619aa004c00300023264005800d191a005400787ab10661e9c010818b15b603d453480110dfe09ec65883c50cbe002200ac061052a0012008c0030002003c0c58adb0f5a1e640488b8d00b200f2007c003000232640c58adb0072003c84c801119425174184925d196500460079099000600040068c8d0016008464c803903162b6c2618005000e32c4659866b239e434c626872b002229445c68c1901e602a2007c00300020034646800b193200e40c58adb0f2620bc00785270ac2156c6588ca109860014659807317aa004e0088091003200f2008c377074a0a543a5868d0b6a) (ReplayFast.packedGroup 0 0x6062c000803915b63264005800d191a003c3d387ad2132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33087 : (runProg 6 (evenMask 217) (s33087,get4 s33087 0) p33087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h68 h72 h76 h80 h84 h96 h103 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7676,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4666,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1859 68),(R (R Z5584 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2558 113),(R Z6537 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,Z7846,(R u65 Z239 65)⟩,⟨(R u84 Z1234 84),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2136,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2136,Z2136⟩,⟨Z2774,Z6973,Z2774,Z2774⟩⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,⟨(R u12 Z1425 12),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2242,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2242,Z2242⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z757 80),Z4444,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5453 u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R Z7504 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7715,(R u65 Z29 65)⟩,⟨Z1117,(R (R Z4722 u60 60) u124 124),Z1117,Z1117⟩,⟨(R Z1946 u40 40),(R Z5616 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2605 113),Z6588,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨Z1327,(R Z4887 u72 72),Z1327,Z1327⟩,⟨Z2165,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2165,Z2165⟩,⟨Z2794,(R Z7011 u40 40),Z2794,Z2794⟩⟩,⟨⟨Z528,Z4218,Z528,Z528⟩,⟨(R u93 Z1486 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5863 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z7231,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4519 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5493 u127 127),Z1736,Z1736⟩,⟨(R u80 Z2468 80),Z6356,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3427,(R Z7543 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7757,(R u65 Z67 65)⟩,⟨Z1172,(R Z4770 u72 72),Z1172,Z1172⟩,⟨Z1971,(R (R Z5650 u60 60) u124 124),Z1971,Z1971⟩,⟨(R u84 Z2661 84),Z6660,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z323,(R Z3982 u72 72),Z323,Z323⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨Z2187,(R (R Z5776 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2840,Z7055,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z569 12),Z4318,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),(R Z5297 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z6070 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),(R Z7270 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z926,(R (R Z4580 u60 60) u124 124),Z926,Z926⟩,⟨Z1773,Z5522,Z1773,Z1773⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7607 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R Z7799 u40 40),(R u65 Z125 65)⟩,⟨Z1201,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1201,Z1201⟩,⟨Z2068,(R Z5680 u103 103),Z2068,Z2068⟩,⟨Z2736,(R Z6909 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),(R Z4034 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨Z2222,(R Z5806 u127 127),Z2222,Z2222⟩,⟨(R u128 Z2881 128),Z7121,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4382,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5430 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z6144,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),Z7346,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z981,(R Z4624 u103 103),Z981,Z981⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6472,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R Z7652 u40 40),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7694,(R u1 Z16 1)⟩,⟨(R u93 Z1077 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u68 Z1864 68),Z5592,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u49 Z2577 49),Z6543,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z250,Z3842,Z250,Z250⟩,⟨(R u29 Z1255 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2149,(R (R Z5717 u96 96) u103 103),Z2149,Z2149⟩,⟨Z2778,Z6977,Z2778,Z2778⟩⟩,⟨⟨Z504,(R (R Z4178 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1468 29),(R Z5211 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),(R Z5842 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,Z7165,Z2965,Z2965⟩⟩,⟨⟨Z776,(R (R Z4457 u60 60) u124 124),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5459 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),Z6248,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,Z7508,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z7725,Z35⟩,⟨Z1142,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1142,Z1142⟩,⟨Z1954,(R Z5624 u127 127),Z1954,Z1954⟩,⟨(R u113 Z2615 113),(R Z6604 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3877,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1331,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1331,Z1331⟩,⟨Z2174,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2174,Z2174⟩,⟨Z2801,Z7025,Z2801,Z2801⟩⟩,⟨⟨Z551,Z4227,Z551,Z551⟩,⟨(R u93 Z1492 93),(R Z5261 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u124 124),(R Z7240 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z883,(R Z4531 u96 96),Z883,Z883⟩,⟨Z1751,(R (R Z5503 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u128 Z2478 128),Z6368,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3452,Z7569,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R Z7771 u40 40),(R u65 Z71 65)⟩,⟨Z1186,(R (R Z4776 u72 72) u103 103),Z1186,Z1186⟩,⟨Z1975,(R Z5656 u96 96),Z1975,Z1975⟩,⟨(R u84 Z2670 84),Z6680,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z3995 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨Z2198,(R (R Z5783 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2853,Z7061,Z2853,Z2853⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4334,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7312 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4595,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,(R Z5531 u127 127),Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z7614,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7804 u40 40),(R u65 Z129 65)⟩,⟨Z1209,(R Z4814 u72 72),Z1209,Z1209⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5685 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2751,Z6920,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R Z5164 u127 127),Z1405,Z1405⟩,⟨Z2229,(R (R (R Z5815 u60 60) u124 124) u127 127),Z2229,Z2229⟩,⟨Z2889,(R Z7129 u40 40),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z709 80),Z4406,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6160,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7362 u40 40),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5556 u60 60) u124 124),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2530 49),Z6488,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,Z7656,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7703,(R u65 Z21 65)⟩,⟨Z1091,(R (R Z4700 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z5597 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z263,Z3849,Z263,Z263⟩,⟨(R u93 Z1292 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,(R (R Z5724 u96 96) u127 127),Z2154,Z2154⟩,⟨Z2782,Z6987,Z2782,Z2782⟩⟩,⟨⟨(R Z509 u76 76),Z4183,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5224 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2263 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2972 u60 60),Z7215,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4462,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5463 u96 96) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R Z6264 u40 40),Z2435,Z2435⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,Z7734,(R u1 Z43 1)⟩,⟨Z1146,(R Z4732 u127 127),Z1146,Z1146⟩,⟨Z1961,(R Z5630 u103 103),Z1961,Z1961⟩,⟨Z2628,(R Z6620 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1343,(R (R Z5070 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2179,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2179,Z2179⟩,⟨Z2817,Z7041,Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R Z4243 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6040,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3017,Z7255,Z3017,Z3017⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5511,Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R Z6372 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R Z7580 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7778,(R u1 Z101 1)⟩,⟨Z1192,(R Z4799 u72 72),Z1192,Z1192⟩,⟨Z1996,Z5663,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R Z4016 u72 72),Z356,Z356⟩,⟨Z1370,Z5128,Z1370,Z1370⟩,⟨Z2210,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2210,Z2210⟩,⟨(R u128 Z2868 128),(R Z7099 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4354,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5418,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6108,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z7332,Z3158,Z3158⟩⟩,⟨⟨Z962,(R (R Z4610 u60 60) u124 124),Z962,Z962⟩,⟨Z1800,(R Z5537 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,Z7636,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3800,(R Z7809 u40 40),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1216,(R Z4821 u72 72),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z5694,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2763,Z6948,Z2763,Z2763⟩⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,⟨Z1409,(R (R Z5175 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2233,(R Z5821 u103 103),Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R Z7137 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z722,Z4414,Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),Z6184,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7375 u40 40),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R Z4642 u103 103),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1849,(R (R Z5565 u103 103) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6508,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3581,(R Z7663 u40 40),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7708 u40 40),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z4711 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1924,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6573,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3857,Z281,Z281⟩,⟨Z1307,(R (R Z4879 u72 72) u103 103),Z1307,Z1307⟩,⟨Z2159,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z2159,Z2159⟩,⟨Z2786,(R Z7001 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z516 12),Z4194,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1476 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2279,(R (R Z5857 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2989,Z7224,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4503 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5482 u103 103),Z1712,Z1712⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6284,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3395,(R Z7539 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R Z7743 u40 40),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1155,Z1155⟩,⟨Z1967,(R (R Z5640 u60 60) u124 124),Z1967,Z1967⟩,⟨(R (R Z2652 u20 20) u60 60),Z6640,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨Z1349,(R (R Z5099 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2183,(R Z5764 u103 103),Z2183,Z2183⟩,⟨(R Z2836 u103 103),Z7046,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4250 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1500,(R Z5286 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6057,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R Z7265 u40 40),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4551 u96 96) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1762,Z5517,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6388,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7597 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3764,Z7785,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1197,(R Z4804 u72 72),Z1197,Z1197⟩,⟨(R Z2001 u40 40),Z5670,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2720 113),Z6901,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),(R Z4024 u72 72),(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨Z1383,(R Z5141 u96 96),Z1383,Z1383⟩,⟨Z2217,(R (R Z5799 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2876,(R Z7110 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4360 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5424,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),Z6128,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z7339,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4619 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),(R (R Z5541 u96 96) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6456,Z2522,Z2522⟩,⟨Z3531,Z7643,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3820,Z7821,(R u65 Z226 65)⟩,⟨(R Z1224 u20 20),(R (R Z4830 u72 72) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2121 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6959,Z2770,Z2770⟩⟩,⟨⟨Z476,(R Z4147 u96 96),Z476,Z476⟩,⟨Z1413,(R (R Z5180 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2238,(R (R Z5827 u103 103) u127 127),Z2238,Z2238⟩,⟨(R u113 Z2934 113),(R Z7147 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4433,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5447,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u45 Z2384 45),Z6200,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3321,(R Z7493 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z4660,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u68 Z1854 68),(R (R Z5574 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z7668,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,Z7679,(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),Z4668,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u68 Z1860 68),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2574,(R Z6538 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨(R u84 Z1240 84),(R Z4847 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2140,(R Z5707 u127 127),Z2140,Z2140⟩,⟨Z2775,(R Z6974 u40 40),Z2775,Z2775⟩⟩,⟨⟨Z495,Z4163,Z495,Z495⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5192 u127 127),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2243,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z2243,Z2243⟩,⟨Z2953,Z7154,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z758 80),Z4450,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5455 u96 96),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3331,Z7505,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7716,(R u65 Z30 65)⟩,⟨Z1119,(R (R Z4723 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1948 u40 40),Z5618,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2612 113),Z6592,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨Z1328,(R (R Z4888 u72 72) u127 127),Z1328,Z1328⟩,⟨Z2170,(R (R Z5737 u96 96) u127 127),Z2170,Z2170⟩,⟨Z2795,(R Z7012 u40 40),Z2795,Z2795⟩⟩,⟨⟨Z531,Z4220,Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z5257 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7232,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4522 u96 96) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R (R Z5496 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u128 Z2469 128),Z6360,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3433,(R Z7544 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7761,(R u65 Z68 65)⟩,⟨Z1177,(R Z4771 u72 72),Z1177,Z1177⟩,⟨Z1972,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1972,Z1972⟩,⟨(R u84 Z2664 84),Z6664,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z340,(R Z3990 u72 72),Z340,Z340⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨Z2841,Z7056,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z575 12),Z4322,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),Z5299,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6072 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7281,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z927,(R Z4586 u127 127),Z927,Z927⟩,⟨Z1774,Z5526,Z1774,Z1774⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R Z7608 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7800 u40 40),(R u65 Z126 65)⟩,⟨Z1203,(R Z4811 u72 72),Z1203,Z1203⟩,⟨Z2070,(R Z5681 u103 103),Z2070,Z2070⟩,⟨Z2748,Z6910,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),(R Z4035 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2223,(R (R Z5808 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u128 Z2883 128),Z7122,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4390 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5431,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6148,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),Z7351,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z988,(R Z4627 u103 103),Z988,Z988⟩,⟨Z1821,(R (R Z5548 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6476,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,Z7653,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7695,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R (R Z4684 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1865,Z5594,Z1865,Z1865⟩,⟨(R u49 Z2578 49),Z6544,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z259,Z3843,Z259,Z259⟩,⟨(R u93 Z1281 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z5718 u96 96),Z2150,Z2150⟩,⟨Z2779,Z6979,Z2779,Z2779⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4179 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1469 29),Z5216,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2255 12),(R (R Z5844 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2969 u60 60),Z7176,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4458 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5460 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6252,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z7509,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7728,(R u1 Z40 1)⟩,⟨Z1143,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1143,Z1143⟩,⟨Z1956,(R Z5626 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z6608 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3878,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1333,Z1333⟩,⟨Z2176,(R (R Z5746 u96 96) u127 127),Z2176,Z2176⟩,⟨Z2804,Z7029,Z2804,Z2804⟩⟩,⟨⟨Z554,Z4238,Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z5871 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z7245,Z2999,Z2999⟩⟩,⟨⟨(R Z904 u20 20),(R Z4534 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1752,(R (R Z5506 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u80 Z2479 80),(R Z6369 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3454,(R Z7570 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7772 u40 40),Z88⟩,⟨Z1187,(R Z4778 u72 72),Z1187,Z1187⟩,⟨Z1976,(R Z5658 u96 96),Z1976,Z1976⟩,⟨(R u84 Z2673 84),Z6681,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4003 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R (R Z5124 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2199,Z5784,Z2199,Z2199⟩,⟨(R (R Z2864 u40 40) u64 64),Z7064,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4342,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7318,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),Z4596,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,(R Z5533 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R Z7805 u40 40),(R u65 Z130 65)⟩,⟨Z1210,(R (R Z4815 u72 72) u96 96),Z1210,Z1210⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5686 u103 103) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2754,Z6921,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z5166 u103 103),Z1406,Z1406⟩,⟨Z2230,(R Z5817 u103 103),Z2230,Z2230⟩,⟨Z2893,Z7130,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4410 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z6164,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R Z7370 u40 40),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1845,(R Z5560 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z6496,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,(R Z7660 u40 40),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7705 u40 40),(R u65 Z22 65)⟩,⟨Z1095,(R Z4706 u127 127),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z5599 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z265,Z3850,Z265,Z265⟩,⟨(R u93 Z1293 93),(R (R (R Z4858 u72 72) u96 96) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R (R Z5725 u96 96) u103 103),Z2156,Z2156⟩,⟨Z2783,Z6990,Z2783,Z2783⟩⟩,⟨⟨(R Z511 u76 76),(R Z4186 u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),Z5229,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2269,Z2269⟩,⟨Z2978,Z7217,Z2978,Z2978⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4466 u127 127),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5470 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6268,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3392,(R Z7523 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7739,(R u1 Z44 1)⟩,⟨Z1147,(R Z4755 u72 72),Z1147,Z1147⟩,⟨Z1962,(R (R Z5635 u60 60) u124 124),Z1962,Z1962⟩,⟨(R Z2649 u60 60),(R Z6624 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z306,Z3882,Z306,Z306⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨Z2180,(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),Z2180,Z2180⟩,⟨Z2820,Z7042,Z2820,Z2820⟩⟩,⟨⟨Z558,(R (R Z4244 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z7257 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z908,(R (R (R Z4544 u60 60) u96 96) u124 124),Z908,Z908⟩,⟨Z1759,Z5512,Z1759,Z1759⟩,⟨(R u49 Z2492 49),Z6376,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,Z7581,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,Z7779,(R u1 Z102 1)⟩,⟨Z1193,(R Z4800 u72 72),Z1193,Z1193⟩,⟨(R Z1998 u40 40),(R Z5664 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2708 113),Z6885,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z4018 u72 72) u103 103),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1374,Z5132,Z1374,Z1374⟩,⟨Z2211,(R Z5790 u103 103),Z2211,Z2211⟩,⟨(R u128 Z2871 128),Z7100,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4357 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5420 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R Z7335 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4611 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,(R Z5538 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3810,(R Z7810 u40 40),Z194⟩,⟨Z1217,(R Z4822 u72 72),Z1217,Z1217⟩,⟨(R u109 Z2110 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2764,(R Z6951 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z471 12),Z4134,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,Z5176,Z1410,Z1410⟩,⟨Z2235,(R (R Z5822 u103 103) u127 127),Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z7141,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,(R Z4418 u127 127),Z724,Z724⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6188,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z7386,Z3317,Z3317⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z4646 u103 103) u127 127),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u68 Z1851 68),Z5568,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2551 113),Z6512,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z7664 u40 40),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7709 u40 40),(R u65 Z26 65)⟩,⟨Z1111,(R (R Z4712 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1934,Z5611,Z1934,Z1934⟩,⟨(R u113 Z2602 113),Z6576,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨Z1321,(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),Z1321,Z1321⟩,⟨Z2160,(R (R Z5730 u96 96) u103 103),Z2160,Z2160⟩,⟨Z2787,Z7005,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z518 12),Z4198,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R Z5246 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2290 u76 76),(R Z5859 u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2990,Z7227,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4504 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6288,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3397,(R Z7540 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,(R Z7745 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,(R Z4766 u72 72),Z1158,Z1158⟩,⟨Z1968,(R Z5642 u127 127),Z1968,Z1968⟩,⟨(R (R Z2653 u20 20) u60 60),Z6644,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨Z1350,(R Z5101 u127 127),Z1350,Z1350⟩,⟨Z2184,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2184,Z2184⟩,⟨(R (R Z2837 u103 103) u127 127),Z7047,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4251 u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6059,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7266 u40 40),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4558 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1763,(R (R Z5518 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7598,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3765,Z7789,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1198,(R (R Z4805 u72 72) u103 103),Z1198,Z1198⟩,⟨(R Z2002 u40 40),(R Z5671 u127 127),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2726 113),Z6905,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u40 40),(R Z4027 u72 72),(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z379 u4 4) u16 16) u40 40)⟩,⟨Z1386,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2219,(R Z5801 u127 127),Z2219,Z2219⟩,⟨(R u128 Z2877 128),Z7111,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨(R Z1552 u96 96),Z5426,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2336 45),Z6132,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3183,Z7341,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z971 84),(R Z4620 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,(R Z5543 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6460,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,(R Z7644 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3821,Z7825,(R u65 Z227 65)⟩,⟨(R Z1226 u20 20),(R Z4831 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2122 109),(R Z5701 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6960,Z2771,Z2771⟩⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,⟨Z1414,(R Z5182 u127 127),Z1414,Z1414⟩,⟨Z2239,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2939 113),(R Z7148 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4435,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),Z5448,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2385 45),Z6208,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,Z7501,Z3325,Z3325⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z4662 u60 60) u124 124),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1855,(R Z5576 u127 127),Z1855,Z1855⟩,⟨(R u113 Z2555 113),Z6528,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,Z7669,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7680,(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R Z4671 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1862 68),Z5588,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2575,(R Z6540 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4848 u72 72) u127 127),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2144,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2144,Z2144⟩,⟨Z2776,Z6975,Z2776,Z2776⟩⟩,⟨⟨Z502,Z4167,Z502,Z502⟩,⟨(R u84 Z1441 84),Z5208,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2246 12),(R (R Z5837 u103 103) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2956,Z7159,Z2956,Z2956⟩⟩,⟨⟨(R u80 Z759 80),Z4451,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5456 u96 96) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z6240,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3333,Z7506,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7720,(R u65 Z31 65)⟩,⟨Z1127,(R (R Z4724 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1951,(R (R Z5622 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2613 113),Z6596,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨Z1329,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1329,Z1329⟩,⟨Z2171,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2171,Z2171⟩,⟨Z2796,(R Z7014 u40 40),Z2796,Z2796⟩⟩,⟨⟨Z538,(R Z4222 u103 103),Z538,Z538⟩,⟨(R u93 Z1489 93),(R Z5259 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),Z7233,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4523 u96 96) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z5498 u127 127),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6364,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R Z7769 u40 40),(R u65 Z69 65)⟩,⟨Z1181,(R Z4772 u72 72),Z1181,Z1181⟩,⟨Z1973,(R Z5652 u127 127),Z1973,Z1973⟩,⟨Z2666,Z6668,Z2666,Z2666⟩⟩,⟨⟨Z343,(R Z3991 u72 72),Z343,Z343⟩,⟨Z1357,(R (R Z5112 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2189,(R Z5778 u127 127),Z2189,Z2189⟩,⟨Z2844,Z7057,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z581 12),(R Z4326 u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1506 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3051 u127 127),Z7285,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z934,(R Z4591 u103 103),Z934,Z934⟩,⟨Z1784,Z5527,Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R Z7609 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7801 u40 40),(R u65 Z127 65)⟩,⟨Z1204,(R (R Z4812 u72 72) u127 127),Z1204,Z1204⟩,⟨Z2073,(R Z5682 u103 103),Z2073,Z2073⟩,⟨Z2749,Z6914,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5162 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2224,(R (R Z5811 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u128 Z2884 128),Z7124,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z696,Z4394,Z696,Z696⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z6154,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z7354 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4630 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1826,(R Z5550 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6480,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,Z7654,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7697 u40 40),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z4698 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R (R Z5595 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z6548,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨(R u93 Z1286 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2151,Z2151⟩,⟨Z2780,Z6980,Z2780,Z2780⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4180 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2257 12),(R (R Z5847 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2970 u60 60),Z7203,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4459 u60 60) u124 124),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6256,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,Z7510,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7730,(R u1 Z41 1)⟩,⟨Z1144,(R Z4730 u127 127),Z1144,Z1144⟩,⟨Z1957,(R Z5628 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R Z6612 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3879,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,(R (R (R (R Z4902 u60 60) u72 72) u124 124) u127 127),Z1341,Z1341⟩,⟨Z2177,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2177,Z2177⟩,⟨Z2807,Z7037,Z2807,Z2807⟩⟩,⟨⟨Z555,Z4239,Z555,Z555⟩,⟨(R u93 Z1494 93),(R Z5266 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,(R Z7249 u40 40),Z3011,Z3011⟩⟩,⟨⟨(R Z905 u20 20),(R Z4538 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1753,Z1753⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6370 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3455,Z7571,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R Z7773 u40 40),(R u1 Z99 1)⟩,⟨Z1190,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1190,Z1190⟩,⟨Z1989,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1989,Z1989⟩,⟨(R Z2675 u124 124),Z6683,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4006 u72 72) u96 96),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,Z5125,Z1368,Z1368⟩,⟨Z2203,(R Z5785 u127 127),Z2203,Z2203⟩,⟨(R (R Z2866 u40 40) u64 64),Z7083,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4344,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1510 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7320,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4599,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1791,(R (R Z5534 u96 96) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7634,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3797,(R Z7806 u40 40),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1211,(R Z4817 u72 72),Z1211,Z1211⟩,⟨(R Z2082 u72 72),(R (R Z5690 u60 60) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2757,(R Z6924 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z455,(R (R Z4046 u72 72) u127 127),Z455,Z455⟩,⟨Z1407,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨Z2231,(R Z5819 u103 103),Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z7131,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4411 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z6172,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R Z7371 u40 40),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1846,(R Z5561 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2532 49),Z6500,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7661 u40 40),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7706 u40 40),(R u65 Z23 65)⟩,⟨Z1102,(R (R Z4709 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R Z5601 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u93 Z1299 93),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,(R (R Z5727 u96 96) u103 103),Z2157,Z2157⟩,⟨Z2784,(R Z6993 u40 40),Z2784,Z2784⟩⟩,⟨⟨Z512,(R Z4187 u127 127),Z512,Z512⟩,⟨(R u29 Z1474 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,(R Z5852 u127 127),Z2270,Z2270⟩,⟨Z2979,(R Z7219 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4494,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6272,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3393,(R Z7531 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7741 u40 40),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z4757 u72 72) u96 96),Z1148,Z1148⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨(R (R Z2650 u20 20) u60 60),Z6632,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z307,Z3883,Z307,Z307⟩,⟨Z1346,Z5089,Z1346,Z1346⟩,⟨Z2181,(R (R Z5752 u96 96) u127 127),Z2181,Z2181⟩,⟨(R (R Z2834 u103 103) u127 127),Z7043,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),Z4246,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),Z7258,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4546 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,(R Z5513 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2497 49),Z6380,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7780,(R u1 Z103 1)⟩,⟨Z1195,(R Z4801 u72 72),Z1195,Z1195⟩,⟨(R Z1999 u40 40),Z5665,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6893 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R (R Z4019 u72 72) u103 103),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨Z2212,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2212,Z2212⟩,⟨(R u128 Z2874 128),Z7101,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4358 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z6120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),Z7336,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4612 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6449,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7638,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,(R Z7812 u40 40),(R u1 Z195 1)⟩,⟨Z1221,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1221,Z1221⟩,⟨(R u109 Z2115 109),Z5696,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,Z6952,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z472 12),Z4138,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1411,(R Z5177 u127 127),Z1411,Z1411⟩,⟨Z2236,(R Z5824 u103 103),Z2236,Z2236⟩,⟨(R u113 Z2928 113),(R Z7145 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4427 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5442 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z6192,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z4647 u103 103) u127 127),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1852,(R (R Z5569 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z6516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7665 u40 40),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7710 u40 40),(R u65 Z27 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1943,Z5612,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨Z1322,(R (R (R Z4882 u72 72) u103 103) u127 127),Z1322,Z1322⟩,⟨Z2162,(R (R (R Z5731 u96 96) u103 103) u127 127),Z2162,Z2162⟩,⟨Z2791,(R Z7009 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z519 12),Z4206,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),(R Z5247 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5860 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2991,Z7229,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4506,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R Z5487 u103 103) u127 127),Z1733,Z1733⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6352,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3399,(R Z7541 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R Z7746 u40 40),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,(R (R Z4767 u72 72) u127 127),Z1167,Z1167⟩,⟨Z1969,(R (R Z5644 u60 60) u124 124),Z1969,Z1969⟩,⟨(R (R Z2654 u20 20) u60 60),Z6648,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z320,Z3946,Z320,Z320⟩,⟨Z1353,(R Z5104 u96 96),Z1353,Z1353⟩,⟨Z2185,(R (R Z5767 u103 103) u127 127),Z2185,Z2185⟩,⟨(R (R Z2838 u103 103) u127 127),Z7049,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),Z4313,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5291 u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6060,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7267 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4578 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6396,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,Z7601,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3767,(R Z7797 u40 40),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1199,(R Z4808 u72 72),Z1199,Z1199⟩,⟨Z2003,(R (R Z5677 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨Z406,(R Z4030 u72 72),Z406,Z406⟩,⟨Z1388,(R Z5146 u96 96),Z1388,Z1388⟩,⟨Z2220,Z5803,Z2220,Z2220⟩,⟨Z2879,Z7118,Z2879,Z2879⟩⟩,⟨⟨(R Z692 u16 16),(R Z4366 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R (R Z5428 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6136,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3195 128),Z7344,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z979,(R Z4621 u103 103),Z979,Z979⟩,⟨(R Z1817 u103 103),Z5544,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6464 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z7645,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3823,Z7835,(R u65 Z232 65)⟩,⟨(R u84 Z1228 84),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2128 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,Z6971,Z2772,Z2772⟩⟩,⟨⟨Z484,(R Z4158 u103 103),Z484,Z484⟩,⟨(R u12 Z1416 12),(R (R Z5187 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2240,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2240,Z2240⟩,⟨Z2942,(R Z7149 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),(R Z4439 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1628 u64 64),Z5449,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3326,Z7502,Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4663 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u68 Z1857 68),(R (R Z5578 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2556 113),Z6533,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7671,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z7689 u40 40),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1863 68),(R Z5590 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2576 49),Z6541,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨Z1254,(R (R Z4850 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2145,(R (R Z5716 u96 96) u127 127),Z2145,Z2145⟩,⟨Z2777,Z6976,Z2777,Z2777⟩⟩,⟨⟨Z503,Z4175,Z503,Z503⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5209,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u12 Z2249 12),(R (R Z5840 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2963,Z7161,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z760 80),Z4455,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1659,(R Z5457 u96 96),Z1659,Z1659⟩,⟨(R u45 Z2397 45),Z6244,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,Z7507,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7721,(R u65 Z34 65)⟩,⟨Z1128,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1128,Z1128⟩,⟨Z1953,Z5623,Z1953,Z1953⟩,⟨(R u113 Z2614 113),(R Z6602 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1330,Z1330⟩,⟨Z2172,(R (R Z5742 u96 96) u127 127),Z2172,Z2172⟩,⟨Z2797,Z7017,Z2797,Z2797⟩⟩,⟨⟨Z550,(R Z4223 u103 103),Z550,Z550⟩,⟨(R u93 Z1490 93),(R (R Z5260 u96 96) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z7236,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4527 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R (R Z5500 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6366,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3451,Z7559,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7770 u40 40),(R u65 Z70 65)⟩,⟨Z1184,(R (R Z4773 u72 72) u96 96),Z1184,Z1184⟩,⟨Z1974,(R Z5654 u96 96),Z1974,Z1974⟩,⟨(R u84 Z2667 84),Z6676,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3994 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R Z5116 u96 96),Z1358,Z1358⟩,⟨Z2197,(R (R Z5780 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2847,(R Z7060 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4327 u96 96),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5302 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7308,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,(R Z4592 u103 103),Z936,Z936⟩,⟨Z1786,(R (R Z5529 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2512 113),(R Z6420 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z7610 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R Z7803 u40 40),(R u65 Z128 65)⟩,⟨Z1205,(R Z4813 u72 72),Z1205,Z1205⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2750,Z6915,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5163,Z1402,Z1402⟩,⟨Z2225,(R (R Z5814 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u128 Z2886 128),Z7126,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4402,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R Z5435 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z6156,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3304 128),Z7360,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4634 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1832,Z5553,Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6484,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,Z7655,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7698,(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R (R Z4699 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1873 45),Z5596,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2586 49),Z6552,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z262,Z3848,Z262,Z262⟩,⟨(R u93 Z1287 93),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z5723 u96 96),Z2152,Z2152⟩,⟨Z2781,(R Z6984 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R Z508 u76 76),Z4182,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1471 29),Z5220,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2260 12),(R Z5849 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2971,(R Z7207 u40 40),Z2971,Z2971⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4460 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6260,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3384,(R Z7514 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7733 u40 40),(R u1 Z42 1)⟩,⟨Z1145,(R Z4731 u127 127),Z1145,Z1145⟩,⟨Z1960,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1960,Z1960⟩,⟨Z2626,(R Z6616 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R Z299 u72 72),Z3880,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1342,(R (R Z4903 u72 72) u127 127),Z1342,Z1342⟩,⟨Z2178,(R (R Z5749 u96 96) u127 127),Z2178,Z2178⟩,⟨Z2810,Z7040,Z2810,Z2810⟩⟩,⟨⟨Z556,(R (R Z4242 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z5267 u96 96) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6036,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3016,Z7250,Z3016,Z3016⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,(R Z5508 u127 127),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6371 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7774 u40 40),(R u1 Z100 1)⟩,⟨Z1191,(R (R Z4783 u72 72) u127 127),Z1191,Z1191⟩,⟨Z1990,(R (R Z5662 u96 96) u127 127),Z1990,Z1990⟩,⟨Z2681,Z6692,Z2681,Z2681⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4007 u72 72) u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,(R Z5126 u127 127),Z1369,Z1369⟩,⟨Z2209,(R (R Z5786 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2867,(R Z7087 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4350,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5312 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6104,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7328,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4607,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,(R Z5535 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,(R Z7635 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3799,(R Z7808 u40 40),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1215,(R (R Z4818 u72 72) u103 103),Z1215,Z1215⟩,⟨Z2083,(R Z5692 u127 127),Z2083,Z2083⟩,⟨Z2762,Z6947,Z2762,Z2762⟩⟩,⟨⟨Z459,(R (R Z4047 u72 72) u127 127),Z459,Z459⟩,⟨Z1408,(R (R Z5171 u103 103) u127 127),Z1408,Z1408⟩,⟨Z2232,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2232,Z2232⟩,⟨(R u49 Z2907 49),Z7133,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4412 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),Z5439,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z6180,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z7374 u40 40),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u68 Z1848 68),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2549 113),(R Z6504 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,(R Z7662 u40 40),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7707 u40 40),(R u65 Z24 65)⟩,⟨Z1107,(R (R Z4710 u60 60) u124 124),Z1107,Z1107⟩,⟨(R Z1920 u103 103),(R Z5603 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6572 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z272,Z3855,Z272,Z272⟩,⟨Z1304,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1304,Z1304⟩,⟨Z2158,(R (R Z5728 u96 96) u103 103),Z2158,Z2158⟩,⟨Z2785,Z6999,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z513 12),(R Z4188 u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),(R Z5234 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2273,(R (R Z5854 u60 60) u124 124),Z2273,Z2273⟩,⟨Z2982,Z7220,Z2982,Z2982⟩⟩,⟨⟨Z830,(R (R Z4502 u60 60) u124 124),Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6280,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3394,Z7532,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R Z7742 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1154,(R Z4761 u72 72),Z1154,Z1154⟩,⟨Z1966,Z5639,Z1966,Z1966⟩,⟨(R Z2651 u20 20),Z6636,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨Z1347,(R Z5091 u96 96),Z1347,Z1347⟩,⟨Z2182,(R (R Z5758 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2835 u127 127),(R Z7045 u40 40),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4247,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),(R Z5284 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6056,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z7263,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4550 u96 96) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u49 Z2502 49),Z6384,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R Z7589 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7783,(R u1 Z104 1)⟩,⟨Z1196,(R (R Z4802 u72 72) u96 96),Z1196,Z1196⟩,⟨(R Z2000 u40 40),(R (R Z5669 u60 60) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2719 113),Z6894,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4023 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1381,(R (R Z5135 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2215,(R (R Z5795 u103 103) u127 127),Z2215,Z2215⟩,⟨(R u128 Z2875 128),Z7103,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4359 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5423 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),Z6124,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),Z7337,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4618 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1813 u103 103),(R Z5540 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z6452,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,Z7641,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3818,(R Z7813 u40 40),(R u65 Z221 65)⟩,⟨(R Z1223 u20 20),(R (R Z4825 u72 72) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2116 109),(R Z5697 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z6956,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z475 12),(R Z4146 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,Z5179,Z1412,Z1412⟩,⟨Z2237,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2933 113),(R Z7146 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4431,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z5444,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6196,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7489,Z3319,Z3319⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z4659,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u68 Z1853 68),(R Z5571 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7667,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7714,(R u65 Z28 65)⟩,⟨Z1116,(R Z4718 u127 127),Z1116,Z1116⟩,⟨(R Z1945 u40 40),(R (R Z5614 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2604 113),Z6584,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨Z1323,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1323,Z1323⟩,⟨Z2164,(R Z5734 u96 96),Z2164,Z2164⟩,⟨Z2793,(R Z7010 u40 40),Z2793,Z2793⟩⟩,⟨⟨(R u12 Z522 12),Z4214,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z5254,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z5861 u60 60) u124 124) u127 127),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),(R Z7230 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4510 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R Z5491 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u128 Z2467 128),Z6354,(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3412,(R Z7542 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7752,(R u65 Z66 65)⟩,⟨Z1169,(R Z4769 u72 72),Z1169,Z1169⟩,⟨Z1970,(R (R Z5647 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2660,Z6656,Z2660,Z2660⟩⟩,⟨⟨Z321,(R (R Z3963 u60 60) u124 124),Z321,Z321⟩,⟨Z1354,Z5106,Z1354,Z1354⟩,⟨Z2186,(R (R Z5771 u60 60) u124 124),Z2186,Z2186⟩,⟨(R (R Z2839 u103 103) u127 127),Z7051,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z568 12),Z4314,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1503 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7268 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4579 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,(R Z5521 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6404,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7605 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3769,(R Z7798 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1200,(R Z4809 u72 72),Z1200,Z1200⟩,⟨Z2067,(R Z5679 u127 127),Z2067,Z2067⟩,⟨Z2734,Z6907,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R Z4031 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5154 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2221,(R (R Z5804 u60 60) u124 124),Z2221,Z2221⟩,⟨(R u128 Z2880 128),(R Z7120 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4378 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z5429,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R Z6140 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R Z7345 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z980,(R Z4623 u103 103),Z980,Z980⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6468,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3825,Z7844,(R u65 Z233 65)⟩,⟨Z1231,(R (R Z4837 u72 72) u127 127),Z1231,Z1231⟩,⟨Z2133,(R (R Z5705 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2773,Z6972,Z2773,Z2773⟩⟩,⟨⟨Z491,(R Z4159 u103 103),Z491,Z491⟩,⟨(R u12 Z1419 12),(R (R Z5190 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,(R (R Z5834 u103 103) u127 127),Z2241,Z2241⟩,⟨Z2946,(R Z7150 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),Z4442,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5451 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z6216,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩,⟨⟨Z1042,(R (R Z4664 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1858,(R (R Z5581 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,Z7674,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33087 ok33087)
