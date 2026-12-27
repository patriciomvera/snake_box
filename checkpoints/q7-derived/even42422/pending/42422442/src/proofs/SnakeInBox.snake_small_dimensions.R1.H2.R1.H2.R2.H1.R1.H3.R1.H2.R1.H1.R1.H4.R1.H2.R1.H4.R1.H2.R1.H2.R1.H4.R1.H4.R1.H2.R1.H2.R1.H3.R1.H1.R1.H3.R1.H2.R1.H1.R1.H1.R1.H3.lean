import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 8707745983091911983112) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478797) (lf 9076734941847163109446) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 123158993305676) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 91268860657676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16175194349)) (node (node (lf 98966046916740) (lf 9372080982320913285148) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 1130494775464869902) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 12349243412) (lf 8389369933) (lf 8389369933)) (lf 9372063017957968363734)) (node (node (lf 30239724199943) (lf 100067101294636) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 1130538760896692312) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9002902910864219226148) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 9076770936559321677832) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 129756331606096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000834017453136196747268) (lf 7895981168451274506268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 114358605185036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9224480056519836713138)) (node (node (lf 153933104447496) (lf 9371810772940340330536) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559221) (lf 138001058545686) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 136905775554745)) (node (node (lf 1035923583082487942) (lf 1409068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535120453701) (lf 7231754255613330292744) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 7969930279830390702118) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 16174669993) (lf 1572928) (lf 16174669993) (lf 16174669993)) (node (lf 8707854107422429315212) (lf 6124985642184786214924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 135255768875116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745222795) (lf 7527091322972686172188) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9372063014101892137072) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 8781388847497343172622) (lf 136904298930391) (lf 136904298930391)) (lf 9298276040563618513076)) (node (node (lf 14832345237) (lf 117659019165736) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 1130512369261789222) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 108861718052886) (lf 843877) (lf 843877)) (lf 1040507)) (node (node (lf 128104447402121) (lf 7379508373079091216430) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 7969660047360073564168) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751456828358694338600) (lf 1044943977549987910) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 117661166649416) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 9076473701182937939980) (lf 131955422757064) (lf 131955422757064)) (lf 1144046262788374758)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 1130533257969762312) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608356753915930) (lf 82473304375316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204444672243)) (node (node (lf 55528894341157) (lf 95669054717996) (lf 55528894341157) (lf 55528894341157)) (node (lf 21475369020) (lf 1130522266879852612) (lf 21475369020) (lf 21475369020)) (node (lf 7047258149) (lf 91270471270436) (lf 7047258149) (lf 7047258149)) (lf 9335178535360133824700)) (node (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 7674593206973476683784) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 7969885260326791331908) (lf 136904835670185) (lf 136904835670185)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (node (lf 128656552321162) (lf 7969885227341442498568) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727060930605) (lf 8707908146763358076998) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 92369446043676) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 972878683977744396) (lf 122610110881991) (lf 122610110881991)) (lf 16175177937)) (node (node (lf 5838659603) (lf 7895981175048344272936) (lf 5838659603) (lf 5838659603)) (node (lf 1126004373065187498) (lf 16845488142) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 8560172037099036901396) (lf 16980386013) (lf 16980386013)) (lf 9372063017957162926262)) (node (node (lf 10847144912193109417990) (lf 7527136367765052981292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504451858438) (lf 1130534364192292972) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986815079) (lf 8560262117887677497380) (lf 7986815079) (lf 7986815079)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 131953610063926) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 127552476479496) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 8707908156658962727000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049477) (lf 9371720694350722990108) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 138552827412566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8707908114877520871436) (lf 1777753) (lf 1777753)) (lf 68727597867061)) (node (node (lf 153937533632520) (lf 7896107275837910876200) (lf 153937533632520) (lf 153937533632520)) (node (lf 12685058205) (lf 1130533258909286422) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 8707601875600417259542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641238745)) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 8707493781512778776584) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959)) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (node (lf 16174817453) (lf 139650862661696) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192781) (lf 7674512144379207122956) (lf 62128917192781) (lf 62128917192781)) (lf 69826438291503)) (node (node (lf 5435940877) (lf 9297978754052024352796) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 1130480481410842632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007638) (lf 8560036925811680657422) (lf 136354476007638) (lf 136354476007638)) (lf 1135043461982748852)) (node (node (lf 1564823) (lf 139649252048936) (lf 1564823) (lf 1564823)) (node (lf 12819292335) (lf 1130533259983028262) (lf 12819292335) (lf 12819292335)) (node (lf 1594336947366314084) (lf 118757322850326) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2089211)) (node (node (lf 101716168319113) (lf 7084369475098456277038) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7231799291609604079624) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1062963873617641552) (lf 132506789404873) (lf 132506789404873)) (lf 3457321))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 1089971177462849682) (lf 117661166649416) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1522279351986053138) (lf 7231862344203410636812) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 1144046262788341934)) (node (node (lf 945853788350218387) (lf 117658213859356) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 16845438984) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 7305649324896429572116) (lf 2056413) (lf 2056413)) (lf 140204444672215)) (node (node (lf 10773348927599370608644) (lf 9371729710346070769708) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1459221259950293061) (lf 1130537660042870852) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 7852564549) (lf 1044936279626416164) (lf 7852564549) (lf 7852564549)) (lf 140204310388927)) (node (node (lf 15771984011) (lf 136351119769646) (lf 15771984011) (lf 15771984011)) (node (lf 128107668971721) (lf 91268592222216) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 7969930296323065118788) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375425)))) (node (node (node (node (lf 80273610948740) (lf 3457357) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7969930263337716285448) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 130855172161606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 909820592747806859) (lf 9371702679952213475356) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859460773) (lf 2031736) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 1098979473544347660) (lf 135804250415255) (lf 135804250415255)) (lf 7986913395)) (node (node (lf 12282159239) (lf 7084369471799921393704) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 1130511268542185492) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 7969930269934786052116) (lf 16980353181) (lf 16980353181)) (lf 66528440393817)) (node (node (lf 100616656707719) (lf 9298023798844391161900) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007083520135) (lf 1130538762373087342) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 9003056033251550101540) (lf 7449927751) (lf 7449927751)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 134149546344456) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 134154915053656) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 774704907278172292) (lf 8855220867485170778140) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 139654083887216) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 6051207674188580175886) (lf 5973401673) (lf 5973401673)) (lf 139104933028083)) (node (node (lf 1286173) (lf 112161460944936) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 16845553686) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457315920) (lf 891813891356016662) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1121531563521933528)) (node (node (lf 1333122667058085896) (lf 138550008840236) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933166964745) (lf 6124958618387998687240) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 891820490707484740) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 131954281660588) (lf 9150548936441364922432) (lf 131954281660588) (lf 131954281660588)) (node (lf 7583965257) (lf 8781316788803793485836) (lf 7583965257) (lf 7583965257)) (lf 13503584177088541540398)) (node (node (lf 1225023080049508360) (lf 109961632350236) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101717107974313) (lf 1130493675550572552) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 108861181181966) (lf 778333) (lf 778333)) (lf 66528440377399)) (node (node (lf 1581213) (lf 138549740404776) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 138001998348358) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 130851950936086) (lf 1925351) (lf 1925351)) (lf 14020088513050675347548)) (node (node (lf 15637881001) (lf 9371765740242601426990) (lf 15637881001) (lf 15637881001)) (node (lf 119311039013063) (lf 8707538817509052563464) (lf 119311039013063) (lf 119311039013063)) (node (lf 136905372803301) (lf 1071975470918910040) (lf 136905372803301) (lf 136905372803301)) (lf 3522861))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 11363716799950764785700) (lf 8855401035659521736776) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 8707601870102859120652) (lf 1761367) (lf 1761367)) (lf 62129856946257)) (node (node (lf 1946329093) (lf 138548935098396) (lf 1946329093) (lf 1946329093)) (node (lf 417835) (lf 138001058463756) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715)) (lf 136905775308983)) (node (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 1130538759688732742) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 7969876235535350530084) (lf 16443580645) (lf 16443580645)) (lf 1148555359906676926)) (node (node (lf 11068316684945203691532) (lf 7527091336166825705524) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769540) (lf 972878683709308936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 8560262135479863541828) (lf 16040960235) (lf 16040960235)) (lf 3506497)))) (node (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 7896107283534492270646) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 114358336749576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 118761215164496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3020136461) (lf 7084324429206577840156) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 8560172032700990390284) (lf 135804653068487) (lf 135804653068487)) (lf 16443662547)) (node (node (lf 1543675913) (lf 7896026211044618059816) (lf 1543675913) (lf 1543675913)) (node (lf 8389107765) (lf 1130534358286712852) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 118757188632596) (lf 8523604055) (lf 8523604055)) (lf 1693419988264484952)) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 16846340214) (lf 126457260597382) (lf 126457260597382)) (node (lf 6912794663) (lf 882806693175001126) (lf 6912794663) (lf 6912794663)) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 11745468585) (lf 109964048269376) (lf 11745468585) (lf 11745468585)) (node (lf 8707854109071898132676) (lf 828740406157099020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 130857453863016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453707908) (lf 6715425576528734748700) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617327796375) (lf 9371954913417183887446) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 7231862345302922264590) (lf 8120967257) (lf 8120967257)) (lf 139104933028021)) (node (node (lf 10478164998020038606860) (lf 9150503887250951602216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1130531060825522212) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 7305793441184017317910) (lf 15101305049) (lf 15101305049)) (lf 1121531562716496056)) (node (node (lf 11342766217) (lf 9372026947921477763116) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 78074452492296) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 1062957276547874884) (lf 66528037642281) (lf 66528037642281)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 112163608428616) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 6124994649384040972300) (lf 132505178579145) (lf 132505178579145)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 7896125283639350624284) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703145) (lf 1130512367248523272) (lf 106115288703145) (lf 106115288703145)) (node (lf 778315) (lf 6051207677487115059220) (lf 778315) (lf 778315)) (lf 69826975260759)) (node (node (lf 15033958556) (lf 9371954888128416448552) (lf 15033958556) (lf 15033958556)) (node (lf 175926223028284) (lf 138004682702958) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069)) (lf 1139548161054703836)) (node (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 7969732104954111623176) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899561) (lf 15973417070) (lf 136904835899561) (lf 136904835899561)) (lf 3424565))) (node (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 131955086458956) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 90169349013516) (lf 65426781003799) (lf 65426781003799)) (lf 1657386792662138960)) (node (node (lf 99516339626117) (lf 9298239962830412316700) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 1130533258238197772) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1044936278552674324) (lf 1810525) (lf 1810525)) (lf 140204310323415)) (node (node (lf 1026915284316102788) (lf 9371756731943835041836) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112163609419908) (lf 1130531064315183192) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933)) (lf 3195139)) (node (node (lf 11068532865973856010252) (lf 112162266251316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769480) (lf 7305793433487435923464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 129755526299716) (lf 15772246187) (lf 15772246187)) (lf 3195205))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3162439) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739125925) (lf 139650057355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 8781532959386884407304) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 114362497499206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 882806691430170636) (lf 119311441748167) (lf 119311441748167)) (lf 16175194345)) (node (node (lf 98966516703364) (lf 7379472340983537303592) (lf 98966516703364) (lf 98966516703364)) (node (lf 1466539) (lf 1130511268139532302) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 7305793440084505690132) (lf 6241755165) (lf 6241755165)) (lf 9372063017957968363702)) (node (node (lf 56628540203047) (lf 8855256905078282829868) (lf 56628540203047) (lf 56628540203047)) (node (lf 1468229559387750471) (lf 16846094424) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9003074085041038983332) (lf 9076689887159191650340) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 112162400469046) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082829) (lf 118756383326216) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 130855843250256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049483) (lf 8855211860285916020764) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 139654889193596) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 8560262104693537964044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007157)) (node (node (lf 1261056275651919880) (lf 7527172394363048755240) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559213) (lf 1130511268676403222) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 7305649325995941199894) (lf 1827031) (lf 1827031)) (lf 136905775456473)) (node (node (lf 1035927981128999046) (lf 131952938975276) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933166964805) (lf 7674476113383164837896) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 8560226090190170095654) (lf 16577847527) (lf 16577847527)) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 16174817455) (lf 131954281152576) (lf 16174817455) (lf 16174817455)) (node (lf 8707854109071898083468) (lf 828743704692031500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574823) (lf 135256305746036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11745222791) (lf 100066027552796) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 9372081028500401651824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 9002749776382260445198) (lf 136903762043081) (lf 136903762043081)) (lf 1135043461982863540)) (node (node (lf 14832345229) (lf 123156577386536) (lf 14832345229) (lf 14832345229)) (node (lf 12953575607) (lf 1130522264866586662) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 7969930271034297679894) (lf 876645) (lf 876645)) (lf 1007731)) (node (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852041) (lf 8559955857719852957704) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205487591464) (lf 13289062470) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260711))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 131954818023496) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 82472767504396) (lf 131956429430988) (lf 131956429430988)) (lf 9372026984762366017710)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424628740264) (lf 1130534357481406472) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1827037) (lf 6125057704176870785044) (lf 1827037) (lf 1827037)) (lf 136905775538391)) (node (node (lf 10773132750418941878276) (lf 95669054717996) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1581247) (lf 1130531062973005892) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 882806693040783396) (lf 7852630117) (lf 7852630117)) (lf 69826975227999)) (node (node (lf 15772000427) (lf 136351119769646) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 7969741112153366380552) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8560181070686570725444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 12684992653) (lf 139650057355316) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 8560181037701221892104) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 9076843028238220197958) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 92369446043676) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 1753174) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1044936278015803404) (lf 122610110881943) (lf 122610110881943)) (lf 16175145169)) (node (node (lf 5838921751) (lf 9297933724652820332584) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1130485979774369812) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 7969885233938512265236) (lf 15101304989) (lf 15101304989)) (lf 9372058511608756486326)) (node (node (lf 100617059377319) (lf 105564659515436) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468229559387742214) (lf 1130537662727225452) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047274567) (lf 8707836070477622345764) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 9003074032256896827400) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 127557845188696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093893) (lf 6715398554930970476572) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 139652339056726) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 127552744914956) (lf 66526963769431) (lf 66526963769431)) (lf 13724936103172250681444)) (node (node (lf 237595) (lf 9150485872852442087464) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 1130534358420930582) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 90170020102166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641238713)) (node (node (lf 57727112241189) (lf 117659287601196) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 9076428662987640897544) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 8707908129171172032550) (lf 16577781927) (lf 16577781927)) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3195245) (lf 4764917767) (lf 4764917767)) (node (lf 16174817449) (lf 123158187999296) (lf 16174817449) (lf 16174817449)) (node (lf 6510223437) (lf 7969660049559096819724) (lf 6510223437) (lf 6510223437)) (lf 110621361578709332567834670)) (node (node (lf 5435940873) (lf 7527136358968959959068) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651826838) (lf 1130481580922486792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 936849887092932622) (lf 136354006221000) (lf 136354006221000)) (lf 2023543)) (node (node (lf 1826967) (lf 117659019165736) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 1130537658029604902) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 8707908120375079010326) (lf 1892581) (lf 1892581)) (lf 2056435)) (node (node (lf 128105521160357) (lf 100067235512366) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 7674521149379438624776) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 1107999869891428432) (lf 136904835915977) (lf 136904835915977)) (lf 3391789))) (node (node (node (lf 335881) (lf 3449251) (lf 335881) (lf 335881)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 7305649320498383061004) (lf 16309215443) (lf 16309215443)) (lf 1144045712696983726)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 1130481581190922252) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 7969732111551181389844) (lf 1827027) (lf 1827027)) (lf 140204444672183)) (node (node (lf 99517413531813) (lf 6715425585324827770924) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299652) (lf 1130538759554515012) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7852564517) (lf 1062950678135930916) (lf 7852564517) (lf 7852564517)) (lf 1148555360443678942)) (node (node (lf 1053937981860438154) (lf 138550143057966) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013001) (lf 882806691161735176) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579047833768) (lf 8560226106682844512324) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 9371810780636921724982) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 135253218738246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 6420241642551826022428) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 2064508) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 12349177868) (lf 135804116164807) (lf 135804116164807)) (lf 7852679219)) (node (node (lf 14429642887) (lf 7379517376979811090472) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 1130512368053829652) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 8560226080294565445652) (lf 1826911) (lf 1826911)) (lf 66528440295513)) (node (node (lf 127005875314855) (lf 7527172396562072010796) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 16846274670) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 127554355527716) (lf 7449927719) (lf 7449927719)) (lf 3408145))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 139650191573046) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 135249057988616) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 135254426697816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918820095354028164) (lf 9150368772665060474908) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 82472901722126) (lf 8120901719) (lf 8120901719)) (lf 136905641320629)) (node (node (lf 10478020865789331144716) (lf 112161460944936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9298023808193998979228) (lf 1130511269615927332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401323098192) (lf 936849887629803542) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1121531563521933496)) (node (node (lf 1333122667058069512) (lf 139649520484396) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729259986953) (lf 828740405888663560) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 936856486981271620) (lf 66528037642343) (lf 66528037642343)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660584) (lf 9298239982621621616704) (lf 131954281660584) (lf 131954281660584)) (node (lf 7584096337) (lf 9076464693983683182604) (lf 7584096337) (lf 7584096337)) (lf 140203907735787)) (node (node (lf 149538950201356) (lf 109961632350236) (lf 149538950201356) (lf 149538950201356)) (node (lf 136901614297269) (lf 1130494775062216712) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 9076734911060837531662) (lf 761939) (lf 761939)) (lf 69827109511255)) (node (node (lf 1843357) (lf 139649252048936) (lf 1843357) (lf 1843357)) (node (lf 2089151) (lf 138003206307928) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 134150485868566) (lf 1990887) (lf 1990887)) (lf 14020088513050675216444)) (node (node (lf 15637749897) (lf 7379562416274619760686) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035271) (lf 9076473698983914684424) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 14497022040) (lf 132506789388489) (lf 132506789388489)) (lf 3359023))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 11363716799950764785684) (lf 9372026963314640552008) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254343) (lf 8781388846397831544844) (lf 65426915254343) (lf 65426915254343)) (lf 62129856913489)) (node (node (lf 3557007381) (lf 139648446742556) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558540946620442) (lf 1130511268005314572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 882806691967041556) (lf 2056403) (lf 2056403)) (lf 140204310421719)) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 16845946950) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8560172045895129923620) (lf 15638241477) (lf 15638241477)) (lf 9408965512754617893054)) (node (node (lf 11068532865973856059428) (lf 105565196386356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 1044936277747367944) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 118760409858116) (lf 15906726091) (lf 15906726091)) (lf 3522881)))) (node (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 8855337975369133785142) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8560262102494514708488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 8707908152260916215888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167620109) (lf 7379472334386467536924) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 136355548954736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7969885229540465754124) (lf 135804116066455) (lf 135804116066455)) (lf 16443662515)) (node (node (lf 5972877333) (lf 9150404808059149271080) (lf 5972877333) (lf 5972877333)) (node (lf 4094009373) (lf 1130537656821645332) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 8707908119275567382548) (lf 15101321431) (lf 15101321431)) (lf 1693419988130267224)) (node (node (lf 127005338427527) (lf 7896125292435443646508) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789254) (lf 5460866824533992112136) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927463) (lf 936849888703545382) (lf 16040927463) (lf 16040927463)) (lf 3358995))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953444525) (lf 112163071557696) (lf 12953444525) (lf 12953444525)) (node (lf 8117504253868195217548) (lf 78074720927756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 134155988795496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 9150666042126304673878) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 7305649321597894688782) (lf 8120901705) (lf 8120901705)) (lf 136905641205941)) (node (node (lf 85837127663780156267462668) (lf 9298077839840896450600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 16845668388) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 8560172038198548529174) (lf 15101305041) (lf 15101305041)) (lf 1121530463204868280)) (node (node (lf 15637749927) (lf 9372062976718496792620) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745221) (lf 828743704423596040) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 13154844740) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 8855355999663247949896) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 7231799293808627335180) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735727)) (node (node (lf 5570224147) (lf 8265060165114212745244) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184565) (lf 1130517864806744072) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007711) (lf 828744804740546580) (lf 1007711) (lf 1007711)) (lf 69826975260727)) (node (node (lf 1351717) (lf 9372026945722454507560) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 138005085356148) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 7969741127546529169444) (lf 7315726437) (lf 7315726437)) (lf 1139548161054703804)) (node (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 8707601867903835865096) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 16376070260) (lf 128108474212521) (lf 128108474212521)) (lf 3506485))) (node (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025331) (lf 136353133035596) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 828753600296828940) (lf 65426780905495) (lf 65426780905495)) (lf 1657386792527921232)) (node (node (lf 810733704834072708) (lf 9372026939125384740892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 1130537656284774412) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1062950677062189076) (lf 6510321741) (lf 6510321741)) (lf 140204310323383)) (node (node (lf 1026919682362613892) (lf 7379517379178834346028) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 1130533263338471512) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676901) (lf 7969885242734605287460) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 11611234469) (lf 1474612) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 7674728314962298044424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 7969930297422576746566) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 107761266884616) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 8560262136579375169606) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9597722763) (lf 6346436651858344083484) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 136353133035596) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 891813890684928012) (lf 135804250415315) (lf 135804250415315)) (lf 16175194321)) (node (node (lf 1237015) (lf 94569274638376) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 1130533258372415502) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 7674728321559367811092) (lf 8389369885) (lf 8389369885)) (lf 9372063017957968232630)) (node (node (lf 10847144907794660253702) (lf 9150404810258172526636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1468220762355195910) (lf 1130533264412213352) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1892455) (lf 108862657576996) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 9371864823832450269238) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 8707908112678497615880) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 134154378182736) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479093899) (lf 9150359765465805717532) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437260579116744491030) (lf 123159664394326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061472918) (lf 9076770938758344933388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727597867123)) (node (node (lf 153937533648916) (lf 109962437656616) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980123837) (lf 1130522263792844822) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 7969732112650693017622) (lf 2089183) (lf 2089183)) (lf 136905775456441)) (node (node (lf 1035927981531652230) (lf 136350985551916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 7969624018563054534664) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 114360350015526) (lf 16040911047) (lf 16040911047)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 12953428137) (lf 136352327729216) (lf 12953428137) (lf 12953428137)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 69826572574767)) (node (node (lf 95667109314694) (lf 100066027552796) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 9372081032898448162936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 9076536752677232869390) (lf 136904298930377) (lf 136904298930377)) (lf 1117027414004498612)) (node (node (lf 990895282651824268) (lf 131952670539816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581247) (lf 1044926379994693659) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 8560226081394077073430) (lf 876647) (lf 876647)) (lf 1007723)) (node (node (lf 11342749833) (lf 98967723868206) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874249) (lf 8707529810309797806088) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 972891881070067792) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 6125057699778824273932) (lf 131956429430984) (lf 131956429430984)) (lf 1080995317913796782)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 1130537656016338952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810643) (lf 828752501322055700) (lf 1810643) (lf 1810643)) (lf 136905775538359)) (node (node (lf 10773348923201055662084) (lf 8855220876281263800364) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1581241) (lf 1130533261996294212) (lf 1581241) (lf 1581241)) (node (lf 7315693637) (lf 891813892295540772) (lf 7315693637) (lf 7315693637)) (lf 14093884496544902398014)) (node (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 8560036922513145774088) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063144) (lf 9076689904751377694788) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 9150666023434607001652) (lf 15906349229) (lf 15906349229)) (node (lf 44535388921925) (lf 8707754990291166740488) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 127556637229126) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 7895963154052764991516) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1835104) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1062950676525318156) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367919587536)) (node (node (lf 12282159251) (lf 98967321215016) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 1130493676355878932) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 8560181044298291658772) (lf 16980353229) (lf 16980353229)) (lf 2039929)) (node (node (lf 96218610196615) (lf 105564659515436) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 16846258284) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 118758262374436) (lf 7047274535) (lf 7047274535)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 129751499767816) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 129756868477016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 95667980976156) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669491) (lf 136355548954736) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 129751768203276) (lf 6510288983) (lf 6510288983)) (lf 13724918087124272316468)) (node (node (lf 221203) (lf 9298059825442386935848) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 1130537656955863062) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 91269531746326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905641107641)) (node (node (lf 57727112241161) (lf 123156845821996) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 76974940848136) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 105564794618024) (lf 136352327729216) (lf 105564794618024) (lf 105564794618024)) (node (lf 7583965261) (lf 8559955859918876213260) (lf 7583965261) (lf 7583965261)) (lf 13503521126143666995246)) (node (node (lf 5435924489) (lf 105563585773596) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 1130484879457419272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 972878684111962126) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 69827109511283)) (node (node (lf 1564815) (lf 123156577386536) (lf 1564815) (lf 1564815)) (node (lf 17114325175) (lf 16845684774) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 127553416003606) (lf 1925349) (lf 1925349)) (lf 2056427)) (node (node (lf 128104447385737) (lf 100067235512366) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 7969669054559328321544) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 13960151120) (lf 136904835915945) (lf 136904835915945)) (lf 3457325))) (node (node (node (lf 598025) (lf 3539321) (lf 598025) (lf 598025)) (node (lf 64324987297813) (lf 136352864600136) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 7969732107153134878732) (lf 14430134419) (lf 14430134419)) (lf 1974385)) (node (node (lf 1946329107) (lf 131951865233436) (lf 1946329107) (lf 1946329107)) (node (lf 499755) (lf 1130493675819008012) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 8560027921910960783380) (lf 1827019) (lf 1827019)) (lf 136905775440087)) (node (node (lf 99517145063557) (lf 7379508371979579588652) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512800755716) (lf 16845930564) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 12349374500) (lf 6778560549) (lf 6778560549)) (lf 1148555360443678910)) (node (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 891813890416492552) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 9076734940747651481668) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440961)))) (node (node (node (node (lf 872488965) (lf 3539277) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8707800026287440527368) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 8560262142076933308496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1946263563) (lf 6641602571436743295004) (lf 1946263563) (lf 1946263563)) (node (lf 6936804533563976614036) (lf 2080894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (lf 7986896947)) (node (node (lf 14429905047) (lf 100066832859176) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 1130522263658627092) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 114359142055956) (lf 6510338135) (lf 6510338135)) (lf 66528306077785)) (node (node (lf 127004935774343) (lf 109962706092076) (lf 127004935774343) (lf 127004935774343)) (node (lf 126458200129735) (lf 1130538762775740532) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986798663) (lf 129753378816036) (lf 7986798663) (lf 7986798663)) (lf 3457297))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 9150548930943806783542) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 5460875833932270125068) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9003074085033454960744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891447050372) (lf 9297942725255005323292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 139654620758136) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 6125057700878335901710) (lf 66526963769417) (lf 66526963769417)) (lf 139104664576181)) (node (node (lf 10478164980977407000588) (lf 7896125290236420390952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1044936278686892054) (lf 15101321433) (lf 15101321433)) (lf 1121531563521802424)) (node (node (lf 101716168335525) (lf 9150666019036560490540) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852101) (lf 8559928836122088685576) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642341) (lf 972885284000301124) (lf 66528037642341) (lf 66528037642341)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 131954281644200) (lf 9372026958916594040896) (lf 131954281644200) (lf 131954281644200)) (node (lf 12396716473473078755400) (lf 81373255860236) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507192090799)) (node (node (lf 149538950201352) (lf 112160655638556) (lf 149538950201352) (lf 149538950201352)) (node (lf 136902151184567) (lf 138001058430984) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 114358739402766) (lf 761931) (lf 761931)) (lf 69827109511223)) (node (node (lf 1843393) (lf 9150548923247225389096) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 138004280049768) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 135249997512726) (lf 1990891) (lf 1990891)) (lf 14020088513050138345532)) (node (node (lf 128105521160329) (lf 105564793733166) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 82472499068936) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 15570763880) (lf 132506789388457) (lf 132506789388457)) (lf 3457327))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 11363716799950764670996) (lf 9372081006510169096264) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48934106488855) (lf 9002749775282748817420) (lf 48934106488855) (lf 48934106488855)) (lf 62129722695761)) (node (node (lf 10182836931262867980292) (lf 9371909845535072895004) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564861) (lf 1130512367516958732) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 891813891221798932) (lf 2056395) (lf 2056395)) (lf 140204310421687)) (node (node (lf 810742502202318980) (lf 8264952087519248678956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907571875973) (lf 1130531063778312272) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 8707745998485074772004) (lf 15638241445) (lf 15638241445)) (lf 3162371)) (node (node (lf 11068532857727317475340) (lf 109963242962996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 1071957875511640072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 9076843027138708570180) (lf 16040943819) (lf 16040943819)) (lf 3547567)))) (node (node (node (node (lf 2483134469) (lf 3162451) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 9298059833138968330294) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 8707836055084459556872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 9076843033735778336848) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167751181) (lf 94568469331996) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 138554572243056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8560181039900245147660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577880275)) (node (node (lf 5972877321) (lf 105564391079976) (lf 5972877321) (lf 5972877321)) (node (lf 8389107757) (lf 16845537300) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 127553281785876) (lf 17114603743) (lf 17114603743)) (lf 136905775554793)) (node (node (lf 819750800968704134) (lf 8265060173910305767468) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 126458200121478) (lf 5534653800828964536328) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577798375) (lf 12349390886) (lf 16577798375) (lf 16577798375)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 16174669997) (lf 112163071557696) (lf 16174669997) (lf 16174669997)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 135255500439656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3154239499) (lf 98966515908636) (lf 3154239499) (lf 3154239499)) (node (lf 105015642742935) (lf 9372062999808240975958) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498056) (lf 7969732108252646506510) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 139104664461493)) (node (node (lf 10537312397) (lf 9371864816135868874792) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 138001058676774) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 107762206408726) (lf 15101272273) (lf 15101272273)) (lf 2056315)) (node (node (lf 101716168335497) (lf 9372080991117006307372) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 7231790284410349322248) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820840) (lf 936857586492899398) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 9298077857433082495048) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 7969669056758351577100) (lf 132506252353737) (lf 132506252353737)) (lf 140203773485231)) (node (node (lf 82814444134824463330082835) (lf 9150503880653881835548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136901614280873) (lf 1130522262853320712) (lf 136901614280873) (lf 136901614280873)) (node (lf 778267) (lf 7674521155976508391444) (lf 778267) (lf 778267)) (lf 69826975031351)) (node (node (lf 29140078370853) (lf 9298275998224501112872) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 2056376) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349)) (lf 1139548161054572732)) (node (node (lf 3154468875) (lf 112161863598126) (lf 3154468875) (lf 3154468875)) (node (lf 119311039013061) (lf 90169080578056) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803273) (lf 16510287990) (lf 136905372803273) (lf 136905372803273)) (lf 3359031))) (node (node (node (lf 109962438189190) (lf 3539325) (lf 109962438189190) (lf 109962438189190)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 7969741114352389636108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507192107241)) (node (node (lf 85771907383428) (lf 9298275991627431346204) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564851) (lf 16845471756) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1071957876316946452) (lf 8389402717) (lf 8389402717)) (lf 140204310192311)) (node (node (lf 1026919682631049348) (lf 7527091331768779194412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125357748953220) (lf 1130534362850115672) (lf 125357748953220) (lf 125357748953220)) (node (lf 16443547845) (lf 8560181053094384680996) (lf 16443547845) (lf 16443547845)) (lf 3293443)) (node (node (lf 11611234445) (lf 123157382692916) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 7969876220142187741192) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560226107782356140102) (lf 1941613) (lf 1941613)) (lf 3260741))))) (node (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 11611185293) (lf 131953475846196) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 7674737322161552801800) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 118760544075846) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 6420223628153316507676) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 138552156323916) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 936849886958714892) (lf 119311441748119) (lf 119311441748119)) (lf 16175177961)) (node (node (lf 3691175955) (lf 94569274638376) (lf 3691175955) (lf 3691175955)) (node (lf 2056363) (lf 1130537656418992142) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 7969876226739257507860) (lf 15101305037) (lf 15101305037)) (lf 9150697582724241866934)) (node (node (lf 10847144912192706764806) (lf 9297978762848117375020) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1468229558448218118) (lf 16846225512) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449944167) (lf 114360215797796) (lf 7449944167) (lf 7449944167)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 1490998) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 8781695088973470040072) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 135253889826896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835723) (lf 9297933718055750565916) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512784544503578662) (lf 136353804124246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 118756651761676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329415221)) (node (node (lf 153937533648904) (lf 109962437656616) (lf 153937533648904) (lf 153937533648904)) (node (lf 12685058221) (lf 1130531059885998102) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297)) (lf 136905775325369)) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8559919828922833928200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8560262118987189125158) (lf 16040911015) (lf 16040911015)) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 16174653609) (lf 138551351017536) (lf 16174653609) (lf 16174653609)) (node (lf 5436448841) (lf 7305577262904345001996) (lf 5436448841) (lf 5436448841)) (lf 69826438324271)) (node (node (lf 1006739465) (lf 9150404801462079504412) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 2056219) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 90169483231246) (lf 123159866687688) (lf 123159866687688)) (lf 1135041812513980596)) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 17114341567) (lf 1130531060959739942) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 114359276273686) (lf 942183) (lf 942183)) (lf 2072827)) (node (node (lf 15637749925) (lf 9150395804158429397038) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745161) (lf 81372987424776) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 1044949475108126800) (lf 136905372803303) (lf 136905372803303)) (lf 3326247))) (node (node (node (lf 73735) (lf 3342711) (lf 73735) (lf 73735)) (node (lf 16308920467) (lf 139651399532616) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 828752500785184780) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1144046262788374702)) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120764072) (lf 1130538755527983112) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810635) (lf 7231862348601457147924) (lf 1810635) (lf 1810635)) (lf 140204444672231)) (node (node (lf 10773348927599102173188) (lf 9297942734051098345516) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 972878685588357156) (lf 7315693605) (lf 7315693605)) (lf 14093884496544365527102)) (node (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 8707610875103090622472) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 108864805060676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 105565330604086) (lf 15906218125) (lf 15906218125)) (node (lf 51132727140421) (lf 108860778528776) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630988) (lf 129755660517446) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 9297915703657241051164) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 1966192) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1071957875780075532) (lf 119311441649815) (lf 119311441649815)) (lf 1990771)) (node (node (lf 14429642899) (lf 9371756729744811786280) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 1130494775867523092) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 108861583835156) (lf 14832738461) (lf 14832738461)) (lf 66528440393833)) (node (node (lf 127005338443943) (lf 8855301941074556616748) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 1130537662861443182) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 8707908128071660404772) (lf 7986864231) (lf 7986864231)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 131953610063926) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301325) (lf 130851011411976) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 130856380121176) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552966797) (lf 95667980976156) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 138554572243056) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 6051198666989325418510) (lf 66526426882121) (lf 66526426882121)) (lf 13724936101522781798452)) (node (node (lf 221195) (lf 9371846801737359360040) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 1130538756467507222) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 882806692101259286) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136904835801273)) (node (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 6051171642093026263048) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 130853024677926) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 131953073684648) (lf 138551351017536) (lf 131953073684648) (lf 131953073684648)) (node (lf 6510223433) (lf 8707529812508821061644) (lf 6510223433) (lf 6510223433)) (lf 13503584177088541573166)) (node (node (lf 149534520999944) (lf 7527172387765978988572) (lf 149534520999944) (lf 149534520999944)) (node (lf 106115288719541) (lf 1130485978969063432) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354476007624) (lf 12349194254) (lf 136354476007624) (lf 136354476007624)) (lf 66528440377431)) (node (node (lf 122058542596238) (lf 136350717116456) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564847) (lf 138001864130628) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 129752439291926) (lf 1990885) (lf 1990885)) (lf 2072701)) (node (node (lf 12416524425) (lf 9297978763947629002798) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 8559964864919107715080) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 1044953873154637912) (lf 128108608430249) (lf 128108608430249)) (lf 3506477))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 11363464594523139899412) (lf 138551887888456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 133055269986450) (lf 8560027917512914272268) (lf 133055269986450) (lf 133055269986450)) (lf 62129856946281)) (node (node (lf 29139004465171) (lf 136349911810076) (lf 29139004465171) (lf 29139004465171)) (node (lf 516139) (lf 1130494775330652172) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415)) (lf 136905775440055)) (node (node (lf 125906229469349) (lf 7527082324569524437036) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221259681832964) (lf 1130537660177088582) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906709733) (lf 7305793448880598712356) (lf 15906709733) (lf 15906709733)) (lf 1148555360443547838)) (node (node (lf 59926403915789) (lf 7084369478396991160372) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 936849886690279432) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 114362363281476) (lf 7449976939) (lf 7449976939)) (lf 3473729)))) (node (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9076734907762302648328) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 9076770976141740277840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263557) (lf 6715389547731715719196) (lf 1946263557) (lf 1946263557)) (node (lf 9002857885867424759972) (lf 139652339056726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 7969876222341210996748) (lf 135804116164759) (lf 135804116164759)) (lf 16577896691)) (node (node (lf 963870385950048390) (lf 100066832859176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 8560262109091584475156) (lf 8523620447) (lf 8523620447)) (lf 1693419988264583256)) (node (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 16846323828) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986798631) (lf 134151425392676) (lf 7986798631) (lf 7986798631)) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 6051171644292049518604) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 129757942218856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828892453707914) (lf 9371729701549977747484) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669463) (lf 139654889193596) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 828752500919402510) (lf 6510288969) (lf 6510288969)) (lf 139104933028069)) (node (node (lf 10478164998020038606868) (lf 8855355982071061905448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 1044925280483049499) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 12349259798) (lf 15101321425) (lf 15101321425)) (lf 9187586568371679461560)) (node (node (lf 12416524455) (lf 9298239971626505338924) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 9076437670186895654920) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1044942878038360132) (lf 66528037642313) (lf 66528037642313)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 6051207673089068548108) (lf 123709085556937) (lf 123709085556937)) (lf 140203907735783)) (node (node (lf 149538950184968) (lf 112160655638556) (lf 149538950184968) (lf 149538950184968)) (node (lf 136901614297257) (lf 1130511267736879112) (lf 136901614297257) (lf 136901614297257)) (node (lf 778323) (lf 118756785979406) (lf 778323) (lf 778323)) (lf 66528440148023)) (node (node (lf 15101075613) (lf 9371909852132142661672) (lf 15101075613) (lf 15101075613)) (node (lf 175926223028284) (lf 138004548485228) (lf 175926223028284) (lf 175926223028284)) (node (lf 133056612319460) (lf 828753601907441700) (lf 133056612319460) (lf 133056612319460)) (lf 139104664527037)) (node (node (lf 8560118005452542083208) (lf 9371810776238875213870) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 828752500516749320) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 15839199340) (lf 136904835899593) (lf 136904835899593)) (lf 3391797))) (node (node (node (lf 92368171745412) (lf 3441021) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716973740197) (lf 1671244) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 9076536751577721241612) (lf 65426915254295) (lf 65426915254295)) (lf 1657386792662171728)) (node (node (lf 99516339626131) (lf 9150666010240467468316) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 1130531059214909452) (lf 1548467) (lf 1548467)) (node (lf 1126021967398977738) (lf 936849887495585812) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 135805995245751)) (node (node (lf 1026919682631073957) (lf 8855247897879028072492) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358017413317) (lf 16846028880) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443613413) (lf 8781532974780047196196) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 11068532865973856059404) (lf 112162266251316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 12349145096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 127556503011396) (lf 16040943787) (lf 16040943787)) (lf 3178821)))) (node (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 9371846809433940754486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 8781623031379431981064) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 127557308317776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 139654083887216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 9076734909961325903884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577880243)) (node (node (lf 5972860937) (lf 105564391079976) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 1130494776001740822) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 6125057705276382412822) (lf 1843423) (lf 1843423)) (lf 136905775554777)) (node (node (lf 1035927981531660455) (lf 9150503889449974857772) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 828739306377019400) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7969876236634862157862) (lf 15638257863) (lf 15638257863)) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 12953444521) (lf 8855355995265201438784) (lf 12953444521) (lf 12953444521)) (node (lf 8707854109071898132620) (lf 6051198665889813790732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 9371756723147742019612) (lf 3154239495) (lf 3154239495)) (node (lf 135802505322647) (lf 9298276037806919712880) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 8560027918612425900046) (lf 123709622509769) (lf 123709622509769)) (lf 1135043461982863588)) (node (node (lf 12684861589) (lf 1376296) (lf 12684861589) (lf 12684861589)) (node (lf 8523341879) (lf 1130511269750145062) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764496) (lf 8560181045397803286550) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1024123)) (node (node (lf 128105521160359) (lf 6715425586424339398702) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 7674512142180183867400) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 972886383511928902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1638472) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 8559964867118130970636) (lf 123159329734856) (lf 123159329734856)) (lf 140203773452463)) (node (node (lf 10134659219) (lf 1277980) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992488) (lf 1130531058946473992) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007699) (lf 8559964871516177481748) (lf 1007699) (lf 1007699)) (lf 113038991888536552793096246)) (node (node (lf 29140078338053) (lf 9372062974519473537064) (lf 29140078338053) (lf 29140078338053)) (node (lf 21475369022) (lf 1130512371275055172) (lf 21475369022) (lf 21475369022)) (node (lf 7047258181) (lf 8707610890496253411364) (lf 7047258181) (lf 7047258181)) (lf 1139548160517701820)) (node (node (lf 11745468587) (lf 1425454) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 828753600028393480) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 7674737355146901635140) (lf 136905372803241) (lf 136905372803241)) (lf 3424567))) (node (node (node (lf 109962438189188) (lf 3359103) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322573477) (lf 139651667968076) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511405016791359471638) (lf 8707610877302113878028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 132507192107217)) (node (node (lf 98966516703378) (lf 9372062967922403770396) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564843) (lf 1130493675953225742) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1098979474081218580) (lf 6510321693) (lf 6510321693)) (lf 135805189939383)) (node (node (lf 30239724216359) (lf 100067101294636) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358017388676) (lf 1130537661385048152) (lf 125358017388676) (lf 125358017388676)) (node (lf 16443547813) (lf 8707755005684329529380) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (node (lf 7181279307) (lf 8560172030501967134728) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 8707800060372300988486) (lf 68727060930667) (lf 68727060930667)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p28150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12727dcc02700ed3ede01380789f6b0f9c7d14fb386ca021c17382e506963ec6142827906113ebe2f786109f5b04f40594f538b3e0f5c7a94ecd84523b327d5c2a31eb23e343e2c7c5101510d621a842709ed124e24984f69f531b842ab4fa780823e1a433c3cd0bcd20e63f388668fff21c441c85488eff1dfc3ff4fa58b3e0f347d1c5730bd13e8614686c4810b02140624087805e04f404381fd01613e7e09e80fc9f3b0ad40d14f9b80320dba7ccc5f10cc93e5e33e859b0cc93e5623882a1022d3d867b086329f27079c1844f91803212927c7c5970546061a7c5c0371f153e362cc8186837f16840df4f8b87c60df27c4c80b0f8a06127c3c59508e60e227c2c1cf00f93e0e34886de9f03001472c4f7f827a3df60028f7b801a03f27bcc20b03fa0c227bbc7f910093dd614681008f8b209c3e24f6990163da42dd4f7389da10e27b8c2250d193dbe2dd82190cda094a7b6c20f086e02d2245c5550cd5121e245848709ed3dae7b185c09ed3209c4234f678b823d961c38f639dfe210a7b0c5550d7d12962b4836e8947128c27584a49d5701847554f5f8d2e15f42ab4f5d8afa3c2a7adc02f027a3c727a6c2a31e993d662ca847b07110b2e028807a85930b2417e82ca9eaf15c439485e89eab1afc130863c9ea7123c1cd4f518aa608a47a7c05903413d362c68049030d3d2e34b87210e0d3d260ea83ef00f90a7e02d839885370a7c17b829a9d2701847494f47891a0e527a2c4e909c60d343b74f43804e01dc00580b49da31bac76846c9806205d2361c0df01f518f6364854f0d8518e631e854d0c713d0622b850708853cfe39f8501013a3bbc30681f710f21f3642c87cc9e7b1aa452747d18fea1f4279dc58b0b813ce60ed821e9e6f16040be4f35810a02c2799c57d0d813cc61a482c299233224645871519213cbe00e81ef02c93cb604280b49e570c24384c69f04d11c1638285530e113ca62d581a49e4f03140f08085042d3c96283837e9e47181c7104f218a4612723efc86b0fbd3c7e38187010582127a78ec08501652176438885c9e3707840084f198b320e1a78bc04d07111abe2b581690d5e1edc42fc85510bd3c5612e83089e2700dc07e4f118b4e155a787c0e7090e11ba786c8371085205e77f88169e170f94016837c9e13155c3a5869d09ed3c1e00e856102d13c162cd85e490ef0bcc3f488810fc121ce19c83588f0721cc3c1882b0a5921a643b87170f0b1e144344f03803a00946224f018f623bfe43788029dfb014403c46998e961a6277dc55f076e0db23c7c78f0f691a6634c84f69df3157c1dd85c09def037c07e40b98a4a0d4c3b840b7816e001c05c4ef59dd214b2779c7490a421bf43b74ef1868e1d24370876e9d8b0ce47624eef863a18343aa4eed862613f428a8eeb8a5e3ba61ae84d5906220cc3f8441d8be2040a20cc41909aa10723afc749068e1dc20e4c50d0ebd040e3a3875d0ebe1a5c2bb855681ff03fc004810280ff00ac2bf828b039205ea03ec07f000a01f2773c05100f91dee01b83788ef3000c3bd87789dcb17d42044edd80be3b72771c7490dc21dbc27586a09dc314bc3b38edf90fe20a23d0c86b0f413b7624d8ea49db70d443b94ed98ae60dda0dfc2b3037e068a76bc56102c93b560db8ed38566068a768c34d0ed93b3e34583d30bd53b362d081bb03413b2e13283089d9309741624ec7806e0402762c31306b92376437884286c30d8446e809d11493b0e06f81168ee71d243b948618af210cc1bf485190de21423bfc77f10c13b063d988449d7f160401c837a9d7b209c3ff4e5b8d16396a3d9c8710f653aee24783d1072d3ae61e98eb78b3e0e6275ac0e106111eee01a829302011e063c087ba844f089c11083089d67026c04e88a29d6309fc2bf869b0d8d1d4639f87509d5f17c43304ead8e9206942d385ab0ee53aae2d683989d5316ac0d14ea78aaa1b02752c5a907393a8e747852e9d4316b41ce4e9f8b5a069274ec50708ae10ea3c7c8630f1d1e7642a879c909b218c4264e9b8d2e1afa74cc50708753a5e284832b1d2b1d1c3af47f990e21fe2749c5ad0345207e440881e9d231e9c41547cb90ea1f2a747ce551055208641988209d1b1ffc41387b89d1717841fd48238ff221c4411476d8e921db2744c7f910e221124e9c33b0682274a743c6a906321d4a742c5f10c693a0e2d186609d0316742f145ed8a961c0a2f5c5eb0a9617b273fc5530aaa198273ec54b0a9a1982726ce4d10f5215e2d187028f0f1e1c42b4e6b863639aa73ac3171ce939ee20284f69cf31d1c19786310ec139de2dc86789cbb1cfc72e4e758e7e141435487529ce70cdc72f4e718fd61e9e43a87a69cdf39841ac47978fe2034c3c4c7890f2d1f5e43a87d69cdb02b40b882169cd7141430487549cd30974733c1df064e0c22732c12b0a0a04da731c0eb0249398672a87ea9cbf09641544e5d8a0a1d4a72dc1d104a539662be837c9caf1ec441bc86f0f7919a6728835e8ccf199c2a886688fe70d643c5c78b0fe51dde3bb88370a911f5642c87d48fa722043e94e5590ea21ca43fc88110fd394e1ae8e5190fe22043f44e4f862204ac1ae80990fe204e4726c7890f59392e0958099027239260698e478f4e21d43c943618132026c4cf435f86c20ba41af4533880610e2298c53309a214c2722c33706bd) (q (ReplayFast.packedGroup 6 0xe1c77f88431982357c0648c65041e10dc7a1422d94c21f9425483f1005a41346c390471ad608b47ff800d00a2349c0648c6f02363db67cf8cec845b00b45308fff00160034028822c9ed314243ac422d86ca0e7c6c380c91ed2046c82d8f191dfe210c6608f6d01fa3b1c09e8279051a2bb463a855d0b7619b43398253200e08b4639505b98d641667cf8ce89ed3348c82c8f190ab619d47b44f6d99de3db461f505998ae3db469450578af218ca6b5cd6914c21f9425483f1005a413403b800b208e0e7c6c38d651e323bfc42180c918ce3db46b58cc18ab619d42dd47e59ac229841e78055073e361c3f28cbf197216342af8cb7108230dc77787f9108a16ec3398cc120a316941ce47e594c201541ec904d1b0e35b43f288411edf032463647e594c201541cf8d8720a23dbc3f280551082032462b9055823630fa7b7c0550fca0154420804520a616342af80c900ee30fc1b280090fea045c3fb87f9054220dc4228f6f0311414e0648c6ea0a329841e78d8700aa21040648c68a09f083c6b5500d8236339a7cec55f201935be1f28d6e9b0336047ce811b19d141360e78d6c9fbb141c21c40b58816104405a8f83841e362a7bbc083003e3dda79fcce50236359a530ca6100f9170e6b48c670b86358a530c1b914c13bbe00f8f3e998b1c343928cc505463e0a530c07d20763bbc69581cf034e3f74530810b1aca3eac6ab4fdd9fba01f2825c2f505994126016857306f53f760e9807d039e3f72823c58d0b3235f27eecd8720763f72822c59d0e4a17a2821c1d300f94106016805500f140fe01184a4a05f097c074500984c603a27bbd02f1e7d17167bb83888b87007c79f858b201115062e285410b8540f642185baa07701541cb487580aa21d281cc7070e020d2c81bc525029d40d620280909ddf3bbc03e50338ff20daa777c1d31dde01f2817c0030fed3bbe77e8027005a004c00480511b0e069c08b82a1205e3bbc65f8cbb186e32e479f87f7106e3e340dc8cb49ddf40bc6c380511dfa00b401381a70012045c1508eef20623eac06481b918c940c60648c6aa05f01441cb502d9ac6104c6334eef872e3bbc6be83b71add40ae7f4855f004640a642287f906dd40462c583869fd3157c2df4fdd9ad20eac6b24fab9e323e263e28f8c9e7f104c77d4f1f8e761a5c39c4eef87560e846b94e878036104c1b54e6b8456392e2d381a0910316b41cd48758b3e0e6a437c5ab1e3d0aae0db82aa90d70c6c7254865805e4042431c5911f1121662c8864c90ab0c7479f4841804e3ffa41fc04f1ffd20f61d78fdc907701347d548338e7e3bba09bc12b026d04e60958138827704ac09d4133825604ca09ac12b02691d963a0876490631cfc73548278e7e3a1a3a9c73f0ea51d5639f87548ecf1d043b347f587763fa23d7c7f50f5d1e663fa879889c320cc2704825906620c2409c83310251e8e41987a28efb209c3be480b904e202a3c8c8270f21204642c88108f9321643e4479590b21e523ecc86b0fb10bce43a82f2901f21d440740dd910203723eec8810fb9207642a88649037218c40d446990de11a2001c86f0005152642085488fc720fc2a4479b907a15223bac83b0a91138641284e088d3207423442f38fc60bca06ec79b01b9000e3ba80028efb1df400150278aaa18d2812c5a507293f2e0238fcaa04701447dc4f8d809a3e327d3c3b11f4d3cbe2b38f2e9e33013478c4f0380423c0a0e4c74703913aee02f8eba9dab017476a46a18e961a823b5c7490ed51dbe3a4876e8ee31d243b845fb8e9a17ea3aec7470eb91d6e3a3875a8eb31d1c3ac47618e8e1d8272ec31f1cb90b0602e82c09dc316a477041bf80ba06fa766c0591d993bce1a68ef281731d2405c4e9f80c23a7a73cc50d1cf14086023804d1969407e216837a8707162c7b58382a03b19b43304fef87763fba773c1cf1dcd406e0de8fd89d5316347548186a0331bc439b50178cde16ea80ac02d079e01ea809c05507313fa60118fe8a02304f407d800f0161403e2d28398a01b16247548f4ca01717c431950099eee0e1a800c0532001237601683f08f7b162c3de88dd1e75401e1298e6704a9401602880769f2b094c12a8e69869239a23f2c1cf1f7d1eb63d682f310661f92401c26b02011f9e02981bd1d411f1e3f387c68f7b1ef440181871f2a0e22801c405087d40060dc80769fff073c03b4ffd809e01e27fdc0771ff3001c0624ff79e1a16fa7fac02d07ca0b2a7f9c117001201da7f8c5a30be2155a7f7c0231df23a247f44ea99e1a1702160c2c11d513fb67b185be9fd716ac0cf42ab8346068415582269e8f16a47a34f9d8e423e727f4c55f06dd3f9e73883569e9716ac15a8f4a9fcb1a6427b8fe381ce11ba7f0c72d09953f7e19583089f133f2c10d8f889e5301741608f289fbb157438a8f3a9fb711d41c44fd985663a4a7d0c05b07393e7634b857d1f413a862d58f9c8933018475044938932124a7a9c05f1ea53b8602f849b073521c628b8ee0909721c44254fd78ad21ab2429c86310a53f56014807a9f1715cc7c54fd3805a01e23f0c8810fc20bca7e8c36504a93f3e193829c9f9b15bc2f8867d0c6d3f2e2c883869f9300a403c4fc78b3e0f6c1cc48398dbe20e43e34fc58de20b227e1c6f109453f060ea807c9f7f00a403b4fbd8a9a19927ddc4f109da) (ReplayFast.packedGroup 6 0xc40bc4c7998f20db26b5c5811ad5072e01a81ca900715b44014e4b8d3609a26cbc05d1da5362e01a857f052605ea6c1c03306f136061e5837c9aff160401c837e9afb02247724d7b8bee07aa6bac0e308dd35ce2aa854d0d8935c606f8289020135be0da8fd89ad700e41be4d69800e1022244c489090613da6b3c41f09ed359611480849ac70d940ac4d618436110a674c5870ce633a26aec53d098d349e2b983df1a4d34a601b8e589a4f00cc80f4651827a3cd20e5c1cb0aea193e144817a8a8b193c2a286509a4b017c75b4d238ada0db2157c59f055d348620185fa9a3f167c2f34cf184ba0b1a677c72f07d217aa157c3d3053d0aae67782ab0a9605ec0bc827703f6089c18482af033933be102828302e933b62d681a0996f0a0c65b4ceb9ff201e2266c4710a7a1332674cfed070d338e1b68e890b7d33662bf817a998f00941d281671d823cea635cc6b1089331627184a09987152c1cc4cbd805601ea65dc57502f132e60159004996f08440ba4cb18ada0594746836e995f16040bd4c7787d601f263ac68b0bcd31ce2c0817898e3081c0bc4c6f80aa3f1a635c7b302cd31a6015807698cb0f5403c4b33845e0212401c0251006059a221c58d035a061221ec43d09ce110a11ac2350b4e0692586c2351c952bfe2c58f6495db012c7ed41bd8d62155a05accc71ada02d402981bd1f72416c6c34a618b56068242cc1e70aad206e23b86de901b21142dd48078b16157c7b347e58fea170e74485ba86d739f4782422d8ade179205accc7209a29846c3822d07de02d46ad87e51a3e032463280271f72003408d8f9f19c502d6530822d07de02d48268d8d14c20f9c386839f1b0e170c78c88071036032442c836b005201dc005800d101a19b434384b908aa102c2088fad18e120363868f9f15da2ce4633436b8e1a166478c88050ff220343e380c915fe201c40d8b0d0cda1a1c1b58455082233bc08d8d28961b166478c88050ff220343e380c915fe2ccc66c811b19ca2c3459cc365166b0b947ca82e69667032478c88050ff23a1a57fc04500a2408c80280090026045c25282a118ea06242b8821b20aa31ca42ccb3318d2408c6908d631f6640321b5c44b19e2008c1b545c394c20f6c6c2422d816a41341168d611b0e1c34530839f1e32201440387f910362bfc2e18d8907ca35cc0648c6f004e3ee4005800d10b2363c1078f430162102c264852702ae115433682548b870e7c6c38f19101a1f1c2cc804707021c342e1836505ca0a847d581890b7208641268d7f07e2416c1078d79166a10446ca4b35900e206c22a85270991170e1cf8f19100a1fe40238d6707ca170c6b180271f72003459a8efb00463e7c6724b35881610448278f4295ff29846c383810e1a12a41f8802d200a2bfc59c8d271ad2032408d8c6f1f6633b257fc70d0e2a35b41b282e71a56046c678828d1b2d08b66b08d8714c202d48268aff18ee08b46be83d91b1108b6116870d195e0f6459a8d231aca0d947bb8c6b19d23ecc8184c6b8b1a011406c80231aba31ac6b58efb0fee20dc00180bd031132be6bd80551f723dba63bd023019231b41ec8c6a95ff361c57f8d7d00aa3ee48294aff9b0e298457f87150e2612a46b68c771a460fc46c08d8298ef01547dc905a986f015403b4aff8e26014481190050012045c6b682b7019231da404c4111df508b611683d91add08b66bd83cf1ae102d68268a61073e361c11683ef07b60f9c05a8aff196a32f465d8cb9204216646758cb108ea0e2440288090ff2207408d8caf005201dc0068cb71a4a30dc7d98cc50e56330a692c01f094a3dd46614ceba046401461b801308260dac63cc7f71dfe3c6205aca61045a0fbc8268d87016a356c3f28d1f019231940138fb90016046c6ab8ce306ca04f40ac8d7501651f9681180c918c902d6530822d07de41341cf8d870fca3c6440287f9208e31e40648c6d004e3ee4811800b001a349405a8f9f19d63cfc011868706da15946c54f3f99d63cfc011836506da09542b28f8298f3361c064902d005201dc0068f9f18f140b66c38a61073e3c6440287f9208e0f9c2cc902d01923a1c66c811b19e141563418f0499b33364011836b081610447a1820f1a513a1e82a8e86a05b20343e388050ff201140289023200a00240098117094a0a840c4821b019231d463985710d063c141b5872b20593a1e62b8e8719b1411e53083e71af13db61078f429b2315c42ce871d0bc91f96530822d07b60fbc6bd904d0fca009c8118d231f72003408d90589aef147c29f4d758a3e141c29f47e594c208b41ed90311b0d093e10c81ed049d08b61168cc68a870d34184422d845a1f948268a61073e361c6bf83f11b0a011c6b090471e32201440680c90ff21f1c2a18d7318de009c8118fb91a4e002c00688591b1e083c7a180b1081604f4676802301b20db43bc8569017a36440c482a11ad20d9439682e490b310442b2836d00463db22a1cd611e323bfc421880710a6411c660905b1ada0d942a1855f0b7619b412a820f1b29150e6ba820f04aa09343368681043216ec6bb854310b1416e0648c789eef0a8415182e50e4e360a73fc21903da09326bfc3e51b1935ae20584111e86083c6bf4d5d808a3dda116c22d198d356673f870a845b29843f284a907e241341cf8d87045a35746ac80470b16))) (q (q (ReplayFast.packedGroup 6 0x1e6a8c2c65f0aad460e13b8216a3031bd42ab4f2388c63c8a8bfc1e31a4145f619b8e6e9db7149476d51798dd63cfa42ac7a722f11fce189907110aa21f417787f2a2f70d2c18451798fd60d7a8bbc34f046d31c60188c70a2eb13c421c507f8c0e41fa8b3d1670ea945ce28290b2a2e30dc42c1516f9062141472690b2a2db155c8b08199058945ae1818216a2d309f410b516790fa1e2c1af5165842e077c129516380d6049a8b0c6e50dde155a8afc09d2185195632a86590aad31e62288c7885570e8457f41b5836a0aaa438c74110e144c61d29130a25b0f1c8964ce9875633a287fc58d21fd435e18990d6998f15b46634807874a201a85ac57d2169419e1a09066a02f161c80b51298aba44a2136c56b04d944060209100a1c715cc8714fdf862e3f7a816c3272059358601f8d6099630094658515d80460dba06ec12d01b9456e18d8f309fb30cfc7ec51438656450a8a0c31f2281359602c8d64a23f15fc88f4d23804a348a86ec57f21b9219e2cf8866a25f0ef47c84d81806e360265bc031196d3d660258f58a2570a0489750db8afa44aa639c03918e542561929094a14f1444853504987ce4122440c06111013cde01c8f369fe30d1c3af8ff10edd408627d84490a5d3cc628190da826f0c7c28287a71caa04dc8108e5c8317062c7984fd98a323f628acc51906761b4c84b835ea2af14741a6876ea2ab141c22d853ea2a70c3c1ab50b586ee143c85a513b8a0644ea8a8c5170a59453e28a84ff0a59453632d80b8a29712b429851498a5a451e76f87649e7f149479f514589aa14ba8a1c6b90eb545062828138a27f00dc830513d8c62072289dc09b027144e61a8865b0ed93ea63738fa8a26f0d4c29280b90ede195c7d4513581ee3c6a81bc353206d44ce01581c5220d10ce212843309ed44c62c580190abe40a479d84b30b8a0dba814c0192051192e2f7864aa25f03847254443807e110a896c55f1f221c542e148038f66200a895c03706fd405e2ad90169d8701447614f618aee3d82894c5890e1e1702136c26d02cd449e261873899d3013467451258ff24452891c00507314486136890ca23f070c86e511d9f020e6288dc1c305313fde7fb8184a22f15b4012911690c701344315119804a15b40b2511786da3a340b251158abe0db2875c3c921d53a8e7518754842b00c410a5113806a441a888c039220d443e340910e9faf083c21880b68eff1dfc7eb510f8b4e08ac7cc42158af608540bc4fb58b3a3ed2886c6870ade18da885c6870ade347a884c5a30cc9441e1049082a20b00a407e51038aea1a2c0e385e6a1e715f48794e579cae0592880c3a7070d33be34581d119dd43fe2ad81ad0b7d43f6282831f0ea933b60308ceca1f71fac1ab50f99d42128287bc56f0bcd439e2bc802d07c2439a7cbc5f11f2d43d635886a0a1e70f741bb4ea79d4e18d2878c5550c7543be0208388a1db17c478850eb8af2439a874c5890e261702873c42b06f5276e10d89daa1cb154431d50e387c61cbc2f450e193f203cc46b489b9136026c4c950df882e0efc1b650dd851605da86dc09f0271436630a86210aad435e27e905ca1ab148c37881150941434e1988511214e3a5435890c88fbf0d6c3ef87eca1a31d342fa84f6a19f13fc7ef50cd821e044c00850cb899e128a864c61f0c26155a863c6b50d7a155a862c5171f8e3b7c29650c380d6035a860c5530a961b1285fc3fb07e6167c1ce50bd89fe42ca7e3c33f1f8d42ee27f90b31d2214b285cc4ff21663a4429750b78a62034c3ccc799106942d62be8d2906fa0bb6055814483f313c427684a083eb07e417681f4a1670c6c04c8138a163119421e50af9bd6304c1d38dfca15b0ee41db8c28a15737bc60283c51bed42a62f98408a14f0cc43ae50a59afa13da839c51120e5428e18790749abf2f6c6c781ad1abd42862bf817ca13f0d44374c6e9213b14843b7483389f64034419509b83160b2284cc65b06a21dc284bce510ec942562848e94a127056c0f8509189fa209a847c1db10a9423623680e8a1170c9474a508989ca1282843c05903394216290875e84eb0c540ae8274a10715ec0bc50818e161ce2810c0eb204141fe2808754a0fb038c83dc69d08dd41e634f8f66a0ef15ec0bb42f18dd61dba138c41b09b214a20f9c15d03e60bc41384fc78a2e3f1a83ac1db03ed41ce1988e94a0e31404419506f8d721d723f1c1971e611df63be87e2a0db188c30b8556a08f1464823506b86761d92410c82108f941561979054a0d305ac14a50678c8a1d9a832c25d0531418e276843ea0c315e41be505f9cde1d4a0c8c191058541761ac8e610ea9416e278843ea0b314243ae50558a12407a829c57d06f5413e3ff8804a09b21fc3b3486d8f1621b2823c6d30ec940c62dc867aa05b05ac14b50218d460a6280fc6271d29403643d88250a5135662d18d589fdb16a41ca4fdf81e604da09dc09302753f6e30688f89fb31b743b242a982160aa27e3c6d50ec93ece12c87e09f5b39f42cd85e6904320844414fab8b52404a7cfc57f02ed3e5620484f69f0721e4408841a82eb00d40ba4f7780be0e5a7bac02b02f121d61ed887490cf15cc4334f6f8d8a1afc12e8fde9ecf03841344f659af60c2211ac05904693cfe1a9876e98f3113463c4f358a3a1dba586c05916193b4e13581669d0f) (ReplayFast.packedGroup 6 0x1b02858c13d21614be62bf86c685770aec1844f65801e098c7b251ff85ba47fa940c33125014bde1a991790dd2045a97ad2c90e114bbe15b82e085770aec97747df866e1f7a931c00724c54bce31692f18d6e1d6a977c0e50e114bb611882cca5d715dc36352e99ca63f62973c5cb07ed46061969180a4af026c92b913aa5cb06ac60948eb81e623aa971c15104a94b867cf90770eb509ce186827292eb0c341878974a5bf051c11b52dd86261d5296dc6e308d6127296cc6e30dda41b296bc5a91e114b5622380d68917154c245500b9cfa402a89ec32f22794b4e1978308a5a30b5c16252cf8afa1b12966c57b0c654b2e0468408a49f493c74a52c9801e0034062524f8c36493a7d9c33d1f6541fe18f907e81f700bc07d52c784ca0b1294ac33b25294b1660c92c39a2a04646a342678e96099c18452c1801e002405952bf801e02ca95ec30d24e53ab61888eaca577178475b52b99fce3f7a95bc6250eb11e5e3cb835ea567143495940ef88c6328206ec0ef01b94ad6192875ca56718ac958c6b70eb1483e1a6920e837b14340e4875d0c3218ac0de52af8b3e155a931c0050189477605d8f318696498a739d07523ba3cc26bdc22f04a108ce1198d7a8fb739cc95747a38f461f6a753c5771d4d39d607982729ce71ebc43e8e748fbf1f7c73952af8a0a3f7a956c683017141fe9258e4d20fd4aae0d78dd4995f00e46574e6182ba35b21abc3131cc20d5a954c009001a01da953c03119b14616018802f0529332e6438bef018e332a88dd11b0539197632e9184a54b15840b352a3861e07da950cef725254a7e14c8035052d4a0e09e9282a403324c9008ccea53b4a4c0158294a5370e7c6914e719ce2454a8b6c34922d94a661c683f88fc707940529034822304443f152978aee18d294ace530ecd4a4e14a927f02f14a462bd8634a51f097435d86b322d93e4e3a68f92a51b154431a410d8222043400851a78e96469a945c32b20dd35ee0458d7aa3b304148ec42ed8a1e0ca417652899f7e3ee40a252878d2e17b435f42a98dae0aa2942c46d09ed05b619480f902d9486e1a5921aa50749fc7438294a503144483980b90be2493a178c34d05e149fe14a857f05313f960a58fe483230d2c0c8517b84ba45ea93ec2970af6471293dc50d0c4a1d8293cd1dd03ed49de08a9242a4eb0d540ac527386760d72938c18303021df2937c06b025149b60278076a4d7148c0a7526989d213d421c52678bba1cea730ce611cb949963d08122a4c7148c08a814ea4c316ac38151e1a3c245ca91bc099246d497e2bb85710d192ece0668bb2a4bb0414092525b9e32370a3b9c59b0ee549663139072a4af391c06b52279f72009c9135255a0e60562929d0051f72014c1665251833608da927cf3f0172168c081523d864e09dc91e4f7b9f7e00a47bd46638b4e198a926c5a10bc90676005819c826b026c09a524b863e44ea732c31f1cc9492623586e30d66471a923c3ed00f949161d28c06a4870974161519180a24642920c119163948fe08d8bc6a47b080c18447738b3a1dca5eec06b17ba2fa27a7c5ab1e9d1db62f28f050b3a1db291dc59d0e0547f631f91fca47311bc27b5237a282391c067523584fa0c22919c17f1b3948c6193817101f20a527fdc04f1ff5484e909922f80a2045a916c05d1cd548ae028804f029d3fce0288ff2a453014c0d15227801602ca912c39f0b8106460888190a4471f743cf5221a00a20fc0a7521f8c3a155a90ec34f1ccd486e3788115058d40f63bb903ca43300140ce52179fd63a7c0ce805d09452f765ee81ab185148560358bf6a40f09748f38e690e96481a11ac52506a608d2909c25f01be0a52908c3130ea5483e37e8772a41b1ae4853520b8c4e450a904cfe70265481e12e8e6906921d348b652058b461c2a901c32722d60a52900c0c717ed47fe35d816f0535428e85190fb861e1f2c87d51fd8d961dca0b6c16d052947ee31587609d5b3f9c89d42359d5a08d48c44e49813639228fcc2ff042d47de31281c8a3eb0c4489d51f38bc21cea8f8cd6b23df13942788440a3db105c6d951eb89c6418a8f4c74d03c60c228f3c32702e61aec14b47898f1203528c0c0af230147963658f3ea393030c8e442ed81f20bb2310c62122e1478e811814ea3c3393472e51dfa14647763e687aaa3b71164314868ca3b302ec81b51d7864e188c0b98216a26f02e43299136a14b050c05790a4a3ab01740d051d38d7e0a628e8c0f701f200428e7c62f0aad3ab67948ead00b240da7dec54b1f7908d611a8ead00ba053a3eac62f22e1087e10f87d50fde454a8e6c18d00e6075a8e5c30305f20a5a8e4c0c10021471e13086a08eff1dfc81f51c5852e0a648e1c03502f1470619b835ca37f04943d187f09dc709843598ee2a37b11041ee843ea37746dc1bf51b984be00428c0c50f02891bee37d9180a36f465c002802d073a0fe23c4c7890fe146d6201840503d546ce01983faa363216418451af806232ea8d6c05b07ed46ae02c8ea0a3531a0405c51a784c20c228d2c54f0a961c1a8d1d16b0539468618481e30aad467e02e8eaca33b0fe41f8802d2009466e019837ea333003c08b519787f60fc402a839ca32b014c0ce5193a00a01dc8c8c04f206d463e04581eaa31b3cfc88480b8a31709dc18451898a4a1daa8c3c6ad10be)) (q (ReplayFast.packedGroup 6 0x4efe3a587490e4e4eea9dec3a5207d4ebe3a58747275d4eee2d4848d0e014ee638a8ef8a76f2da438a8b60a76b157c1df8f9a96e32dbc3878b708d831d2c3a3828b0e5a1b029d9c74b0e8e4be614592f8a763070c5ae53af85161b029d6c74b0e921c04381847105424eae7c48f16a55f1d343a592ae9e5b00c41038f2ca5231a2494850df802a156c86f53a9882e0db2948c74d0e8e082494853a7891a1c2a9d2c55b0cde16f29d1cb7327432db41d38ae8a73f123c7bb539b8e9a1d249cd539d898612729cdc5a50cd54e662b1841106d14e5e2af855d16d14e566b584571afd4e4601683789d4711243038ea29ecf09f47b353858b1a1702953c2890d913fde2c68ff69dd30cec27e8ee8a4b7191443851af863a1824751506f865614248375103868e1dba7b6c28b254d217e1938e6723d21992347c68f10be303a658ccb11eda381c1d68e189edb0ec41e18e029963308c60c83a9181d217e6f383bd1c0d1a3e3478c23074e37ca347c3a3076230120ddc72503761a3c5fb86ad87ce410a347c7230e4a374c34781bb0e4a051c66786ad01963732400c1c7049d1ff61038c728d5b349c0638c9283771c943918dd31eda2fdc0dd868f823a34da127c207235d06ee392824f1b761c8c6e9871d1bb63db45fb912f0fee3bfc9c281bb1dba0fca0ddcee11b8606ec160868e837706ec347cf191b39093e3928dbb0e46374c38e8ddb1eda2fdc89788010f0200649c2856927261674345824f0bce440c0d38d6d196209b40b381ed1a0209ac08e8d3710ca0afe0a39200849f1c946dd87231ba61c746ed8f6d17ee44bc3fb8eff270a4e4c38683d30bc2370c1278f171b3a04741608d36849f2fdc020868b225e1ff442f87f7106e15a45ae859d08e211d469b82c11b3a16641278d6d24b600d40bd817904d60a3c13e81fb0d5a0c2434782bf06a61c2a92dcbf72227047c680424f835232c412781849edb4e1438e87250e46374c6dd8ddb272616747b68dcd18eb0fb463a4f6d83a615a47b6847110ea370c23a8d370582367492d88050ff20da4252915d082200946808dd7222635b292dc87524b53db60e9856918de370c7b683690fee3bfc78b8d9d0582014c69b8fbf023634027b6c40b0822104c6eb8f6d19253c5e2cc8f16a70b1c946dd87231ba616741cf939098eb074c63a50978e461c946e990970ae61c949c25393a726425a9c4c02502d1425e2ec85d7124e17642eb87252711146619d8519212e4cca9c9c7230e4a15cc2eb8dbb0b3a374c9c8c3a3077a2fdc8098dc2a71f0bd417b8ee111020b0a9c6c4651c314e2e275853e94b7113c2258a5aa6ab145c9aa538980fa48529c3c4651b994e165fb83bd1b754e0e2838f730a7d4e06192875aa6ff142c0a251a3864e05ac8d15183864e0c0c8c14e5d8a0a14a47478e5ca69b145c189934c9dd30c4c7749150a6fb19dc3c3882ea6f712e42985377a6ee0d6a9bcc32523ed4dde98287f0a6eb0d5498853738b3e0e529b8c4d524e54dbe30c8d20a6db0c341ad44ab8a2a12ac29645038682452209ac503026944c60209130a6830c449a052f3865e4bca136c02104d9433e18b90ce8f7b01343de41f3862a07ca751c4fd1d454dae25b8a3893930cfc4e44fe786223f9a826c517209a14b29afc48f26bd274619d8339066e27429b4c4b7124d4d9e5fe83b718354d9618e8752a6c7003c07e534186364d027f3cfe702714ce62b99338a6c315f41bf4e4d9c9a41c29afc05f07354d76005800501614d6e2d68556a33710dc8cd5359858212726d1c1af0352368a0f4c1e90bf52fb65f583a517d94c5698a8378a66f4cd45fe933718354d5e1958760a6ab451c297504da09a20a29a9c51720d54d4617e82f5052d4d3e28b934d86763baa9a5c531269313541af534781c603f29a2c5110ec14d0e1fa83710aad298602c8a60a6830c7c4c8533f80da049a99ec3bf1bd14cee0569315087912d64af84b5125d4ce6019837ca66b4cd46f883a71c094cde1d28c08a66b0ecc1df8de0a6670c4c93953318af618ea93fc32923a246e493f532f9fd23a2488a532d8b5a4362530d08714c233c2995c5710aea0a5a8a2c35f0a2e4512994c57306f92aa62568aa8a62b00e498a532789fe222a992c32b218e1d828a4c51722914c8612f9320a1e3153c87853238c3e18941bf5321860a098491c531f865246e48e882989eeb15ec7ba50e58a9643928d0c32723414c7627e84ff11e147b68f68dc8a63737ec70a83b318214c662bc8376a33715e48cd518b85fa0bd414e4d8980520a726abc34d0dea4b1a4c9c41713252f7e02a8cbc85070a0c8c545438e9209742a14bd79baa2f5c0d581af17bd2f5e5eb81ad1aad356e6c48d5b035606bc5f14d5b97b206b46ad4d899b12306c0d48da6925712e425b892aa62f15f435f5315864e00cc01b91a2a6270c0c17c829c94db12e425b8a6ca623149c0ac524380ae0164921489981362262987c329261b46e4184530b8aa6152c35f505f8626417a984c4b914994c1e27e84fb150d49fe0a2801109ca03a28e9d27f23a54c164128530a60712b425c8aa6999b12e438c47898f120d7a528c4ad097229425f8cccd17e2031c644519980164662980ce7122b54bfe19d8e53208d39ce04f860b1ce533961b28ce485770aec0a752fd98e641dc364843ca5f715bc74246c18afe) (ReplayFast.packedGroup 6 0x21bc5a549958afe2df21b4c58b0c9605d456d93b1132a2b5c0d68b3f06d24a445b38b65202e210c77f8fa715da2dac1608b22932b162c127817509520e0432583f70e961d1c53892f9252205d42c5864b132a2e2c8978ae0932b05d4254824f0c960e041fb858b159e265481e8ae4932b2b6c27a84e90e8e29bc58a86090c0e26549238a58962b44b45744acf82ea0da45748adb159e2e3c80b884510861fe477f90df1f962bec6b28b06959f162c896866d0cde198c5c94a7195aa4a440d68b57167a29c45ad912d0cda19bc3318b5894e32b6c9d884f509d215fc638844115e2105c52c464b8c9601fc5ae464b82ea093c3258b5510ba2c5c553811b164d192e0ba802b15b64ec42c593970c962da45388a7395da40145964a7195b620143fc915d16362d6c42ed3b10b29192e42e8a730c9629c456d858b02ea2bb440287f9276216548274a7182ea2b6c2c58aed1016211c279838109de12a4082849f0e2a1d2c1808749060a0b0c38585a316b2405c538464b94e605d438a939700564ec432590051641192e2c5802b02ea2b6c9d8874d0e922b3c553864b0b2a2c2c3fa87f9108a16ec80b866d1d062caa553c02b27624012539caa702ea093c5394acfa00a2c8a539c7150d8213bc1c084a909e612740288b2f08e629ca553c4ef070205d425484f3093a1c54127847514e71cc4553485d80a61b0601593b100ed192e9488b2886d31a14331417596ba2e0c3608b9706d205d45cc42e38e961d242d582b50e0505d65c18727049e2b6c3a5874902ea0b8c2c5885d0e021c0c2388491056a192c59f8b0f163e40fc2e2c04b0b8921762d58b4d17062b6c127872702ea0b8c325cb830d82013456d90110c0320143fc904e85c72d8c58b903f0fee3bfc17185ab1e322d1a171c74b0e921c043818471056a3c5c5a341758e4e093c56d93b10e961d24327828902ea15642a5857b05c61c0415a847118ee18045b18adf170a2d1c00c8f17100a1fe4103836d082e2bda300cae9169a06b49d645c3a7ae16fa2cac02b05124aa40804369849e0e04325866d16ba0da42ca8b79162a0fda2cac36916ba192c3368595049e2b6c36083eb16da170c56f8ae50abe1c3c2dd884510861fe477f93bd1eb22b349e08ace8b87192c5b6824f170e165456d855f2052170a1b4cb5d0c962e0c1b48b6c8b8719b456d8a730b750da6782855f0cda2d849d8922d0d82165456d83690c9e35745728acd0e1e170c81f43698abe2b6c9d8854b0af6365c1b48ae517162d2c7cd8e8921fd0da62af86910e1e16ec42287f910ba4ed41b486ab0c022b826aec06b124d2d8627786cb09e60e042538d5c964b32e41fb4b1580562d842af859515b601fc5bf870f0b76211442187f91dfe4ef47ac8b151ae22c92923c2070881198e3a687490456198a916c02b07d60b2a325c64b049e2e1c5c18b9316da29cc9488b8d0e9239f42af8adb2762491c6388afd082e44543fb87f91dfe21147ac8f3b16624f649ed922d16994f6e0d6900515d14f663a6874b00563c449ebcae9274706b45a65247a762004c00f8179040e2bf2539ca7312b5192e782864b0cde29aa325c64b0a963c145c18a730b2a093c56d93b112b64e5c2dd884516ba1fe4327904f972e2db49de8b1c8c9f00d43274f05849e2e1a325c64b163129ce3608b5c94e34a445ab4a6ba5222e32325c24f0af6192c5c6866f170d192e127857f12b615ec2ac859515b6192c5c285bb10863bfc7ac8fcb1652051c582464b849e3c142bf895b15b6192c55684c314d5256e5c388518e1e2e5a325c57f0ab23c141278adb27622e1c2f785950e9216ec4218eff10a23d647e587770d222cb4583805714e21b64539864b12b60fac10c8ae5034240f60d68b4a94e329c487783eb15c93c162ca824f15b62de45b0855f163215ec2bf8b7b16fe19bc2f786910e1e40f258cc74d0e96155a127c24f07d215d49d892910d164f5c2f2859d16fa2c6427984ef070212745c58b7b2746390258cc24f07d215d45be924725224ec43458f050bca167458c85850bde4f645b48b6116d6158c7d38691209d4f665c185750d164ec42f28585172e44be89787f71dfe44025bec74b0e8e1afa58ccadb27622d9c5be8b89172200642b28fa7100a1fe4252915d171e362c58c53d7849e15d43a6874b0b96155a7c8cb6d1f222e5a127c68b049e11829e8ca670c8a298a923d3b1248e2ba29d1c71108e62a9a127d3d3276213d42749291049e110256dd3d115b60e7c6b593a2a7ab1cbc26753d3a76213d4274843b042a10e29e8c39f276201f29ddd3b109ea13a488887fd087d32f6386874b0e922d8465e93bb16d532f6386870f169e4ebc5b446118bde19bc3084adb95b60e7c6b58b6c95b71d3418384f50e9613bc18084e9060a4f241df8adb26b64b5c2ab85a5197a017c02d8055159e0b3411b8acb15a62b9c57182a30436272a65ed3c9077e0e7c57493b119792b6e9e483b707760efc1cf93b1279e2f7c56d53cf8afe15ec2a5855f06020c1414f8cc3007a017c0308055159e2b4c56e8ae115ca2b2c2c693c515c617bc10d93cd15ce4efc16193a6a79b1a4415185490f8e06229e5d3b100f54f265c393c78aea4aba9e2c74d0e9216943428660a74f1d2c3a485a9274d4f0e00c8808a6b71d343a5935aa69b13f49a646018c021ffa9e0c0351ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x1d345c485a50b86157c325844527a61d242098eef0ff2211480e874b0e9a16942ab857f1716015456d85bb0b1a1dfc5a449958c96111452c493b8e9a1d2c5b28b670af616942ab45958c9611149e9859510a324dc5b2459595b6161c32586730abe1b242e185bb108a1fe47778055088a4f4c9d889370b29170e325844527a61d2c386899510a21c543898b8b172a29bc2e185a920d921463a684f509de13a45bd8b7f0af61c3c96b8b808d93015401593b10d9120fe360864b088a4f4c406c93717091b069d886c10ff700ac61b477fa6b615fc9d88e930b5a0e743bf8b530e2a4064542477fa76213bc2798d6f21f11b261ec807a8d831b043258adb27621d343a58adf15c62b5c2d285570afe2b943bf880d15921fec66088450ff240fc56682070d920a2456a47fb8ff62b7a406c6750ab63bbc3fc88450b761fee2c68ad300c239aa3bfc70f0e2a2b9c56e93bf15a91b063258adb0bde19c43608adf15ae156c2c384110efe2b2477787f70ff61fe442688450c1e33043bb8ad50d4a4ecc572477f8c962b5c208863f088a4f4c56d93b1060e0c046388f2d0a9615fc5658ae50efe295c56e880d073a0184569823713b5203624684c315ce1c3c53d46c180aa1b023bfc77f2731192e30093c90c02192c5bb86cda78a2e4a331c1ad007e3fda325cb7714d620fc32586cd15d2198c3fc8a6b0ab62b6c9d882fb060a2d3c00c8369222a203457846638b0e19bc2ad8adb108a16ec87f8b3d26b615fc5ad87151d560f445a9464b907e1b342c38a6b0cde156c56d93b10c96211442187f9106e4ecc331885115ae2b941b4903f159224ec5664851a7661fe4535855b15b64ec44288d61167e2d2c1b4903f15de2c3c49dc207254d214653587f927662b6c428855b169624ec221c219088524ee5b48b0706d2016c0428afa90a31fe43518f908c9729ac2ad8adb0b761c349d78a6b15b61d3427a84ef09d2214449d871517324b5c9df82e3168643fc3258cbc92772b945ca90ff05c62d2a428c70d275e214241fc6cd0b0e29ac337855b02ea2b6c5af8ad916a220fc3fc884521fe16ec5a0870d05c64ebc5b8483f95b64ec41b48af5040e3db43648b6f051240fc589480d8816081c05b92830d911b360ba86cd16e51dfe3fc8715108a405a366c02b00aa0f549e54663a76213bc27985ad1d2601846b782b507320e741e884a08c972b741e893ce8c0305d45b944a5894a3a249dc45c38e9a1d1c99845478abe40fc3bf87f90a8e20322b4c05300ed05d60ba864a849f1d342cd87490cc105d63a687490ad205d42cd86830cc105d65b6824f0822104c0ba93d315b64ec449b8b8515f2081c6388f2d0d9215fc5828b5705121804366424f8ad22db40ba93d3049e170c5378b850cc62d1c2b28adb27621d2473e8f1918e2201457b87f906d1170e0ba824f27a629e4127817527a629bc33a8b8c849f170c2b48b6d049e05d49e98adb27621d343a4893b170e29cc5388f2d15de06b4564883f15e129c69d88b0115d606b45388aca94e70e043668a57100a0fd43fc911500462c7457e813d1ef5170e3368b870e921d342b4893b16da032477787f9108a170a49dc22b10bb169c33545c396ba2db42af858b15b62c2441f85c28ad32e4c0ba8b6d27a615a442e893b14de2e143398a7902ea4f4c5b683810ad2217456d893b14de2e143398a6307ea4ec42098a7115f129be3a687472599217642e817514b34f4c49b485d82ea4f4c5b6868d0ad31d343a585750aae15d456d93b10e9a1d2c3a385a110ba18cc49d8b491e3220143fc8c7115f2007c2098a5706da172c2b486bf171524ee208867114f121762ba8adb27621d343a5866d127610442098a6f10b924ee53c8a570b92155a49bc74d0e8e15ec104863a907f00ac41f46cd808e4042127cb6d02ea4f4c56d93b10e9a1d2c3a38749049e008c52c856514e615d43258411124624ec49e836d0aae1fdc2c285cb0b3616742e48939126e19c42ff8b910d9a1dda539ca59049e05d49e98adb27621d1c553858b12a224cc303902a901320247448a72954f2dd4208893294b305d45bb817527a62b6c9d88aa7159e249c5858a5917092c2e9d8874d0e961d1c10a857b15ee155c2e48632959f4ec42098932954f093c0ba93d30b162b6c9d88933089a40aa537d3b114dd29ce2c586751fd129c61038f42849f093c325c17516ed0da600f93a8849f2c741b484110826192c1274a6f842a2bf252cc575276221766388af88c9700d49d8857518e24ec48838af8849f104c208824f15e24ec410a8b568b2b3ee457c424fa76205d41c08adb049e249a1b4c17527a64ec4499424f8b2a0fd20bacadb276205d41b48f050b16093c6c589950e1a192c8988ef91fde210c5668eff0056162c537464b849e05d49d88d8b1622192c08d8b228c97093c0ba93b11b162c4465c811f15ad093e782858b06d205d4254824f07022b6c9cb864b276e17044218eff15da2c8c2548adb27622c94493464b82ea12a4782858b06d2093c1c08adb2762192c49383f70056217452c883d0e2a210c7f78eff14df2bb48028b0a94b3162c58d87f50fee3bfc539464b82ea12a41b4824f07022b6c9d8892707ee2a9c254838109de13cc24f894b08ea2c821b4c24f170e192c0ba84a907021d2c277874909e60da438687150e2626545728b95035a) (ReplayFast.packedGroup 6 0x2bf4331817516762db42b6802517222e643a684f509d21d1c20584391a46083c88587f9170e21142c48ce3225219b494b8b968cc721d457486c302ea2cec5b6856d004a2e445cc8b5d036e07445a68b870b2e286420580cb19c62c243398663172528665c88b9916ba06dc5a6859703a22e1c3618b6d07362e0c3a68747143210445c6820f21ca18ec9af85771662256c7ce4a1982ea2cec2b680250e8e445c52e8ce303da19b430486391719264e0668b7690eb3e145ae46c396da2d743618b87077e200e7c28ae88d872db41cd8b8316ba1b0c57483b916ee14f49ea46c38b3e0e6c5c18b5d02ea2cec17d830500aa07547ea8f57163a0a748908b9687372e445cc84ef06020c1427984a907362db43618b31094211dc4408b4d059a0a8c50c83bb077a2e1c43a8ae88d870e6c5c88b990d8634945c346c382ea2cec5b6802516ba1d2c3a385890e260eec2528fef1df22e5c58e8845051a037c401802f25d6264a1cdcb91073616b42cf8b87146a1b0c1e38ae9170300b477e46c397220e6c2d6859f146a2d343618b9515d128d65cc8b870e262d3425484ef06020c142798b3109420b3423b82a3146a046c5c78730873712a45c88b9902ea2cec27784f317022e1c2b0839b21d2210c41b8bed166212847a6888116992fb65c88b8107362d745ca8ae90d863b545a646c382ea2cec5cc8b870ac243a442287b3002e059c1358843106e16242548b5d007e047c0c38b1d054234a401b86c30e6205441704b9580be3f4a1cdcb9117322e045c387130b1212a45ae84ef09e60f1c1e08ae916ee015480790e7053e0e6c5c98b8d161212849d2901b10862d3441b821b008a06125c0c74d0e962e025c8c5a91722404c5744b919dc22cc45ae93bf023a2e0a5c7cd2916392e2e3a5874924752e263a6874b075e0e8c5c38b6d0b422e062b9855696ff05d459d83a9075e0e8c5bb8b8716da349c8738afd1e5e2e325bec5a30e961d2442b870b08e20e241d781bb170d2dee2a5870094d32d740d3817516761d343a584ef09e601f457481af03522e1c5a68ecd037e16845848b310aae15cc5b68b7b19de1a2c5c18b75077a2e64250847714d12dee0658b7693272db45c6817516760c1c27a82fb09d22bf410b844103de264a5bcc30305f20a525bac5eb0b3a425c2f3494d82ba07d2406c80d1219252e4a684ad12952dc619d915296df114c9a54b6b89aa2d8a5b4c5fd20e52d9e28e876a96c70c449394b61869a1dc25afc51720cd2d6e25c8ae696b3024c85b4b5788a62d561a0925a95b7145c56d4ad795ae3f1a5a9c5dd0e712d4627e900d0d912d3e05d90b68f071e0c3aa4b4b87560f145fc4b4986ca2f5a5a3cdc71b660e946de4ae795ce433a58dc51716352d0e6ed8dd50e1e37725a0c4631c412cfe11d8158967b4df42984b2fa15a42aa596c31b1ce52cae18691c096530b5c84d4b27895a3bd2592c4631c31296e2298a5a96470ecc5fd4b21865e3a5258fc3530dd12c6e2958b179d22433a58ac0f302492c4e312907296231a2c2324b0f865e189c3ad4b0b865e407a094c1290f421fb41ad4b079ce245ca582c86d0e352c0e394872d17e52c06198814495f705e414d4af98a1a4a2a57bc6b906560a6257acbed07660efc6d84af39bde105c6504af186264702577c25d059e0d0c1614aeb85ba05ac14d4ae79d2214c2572d37122a12b8e19d914895bb1a1405c4adb889614ba56cc1050232053c05d80d095af3b7c2944ad58a1235da567c509159b147429f4acb8d8e1cea564c51b093d2a9e284851b0a7d29ce982887a94e34cd41d883c7077a378a537c3a3075e2ffa535c3bb181529661df924493b709741939068932b39348ad493d905614c249dc24302b124e626c852e926f009c8d949358b461a047cc485187da1a2c2f547e58b120eec2af87130fc920fe2a585510c6d2036079888a8eff06dc75045bf8ac216fa364c31d0c1213f43aa43698aca0da22e1c509256905d60ba85c28d831bb424e458188ea2cc20bad3b102ea31cc5ae85810c9e4e546bf91811ac5192e18f8e6f21f918061f3807c8b8705d49dd8d7e8b2b4e8c5c34175a762192c22293d302ea18042ca85c319da08a436080cb16051b06208806b1261170e30093c70b862e1a331c22f2735170e2ca81750c9611149e98adb27621d343a486750ab6170c59f858d035a00fc87f86631086086441b81870d8210545798c711e5a152c5818d610cd62d9a360c2a10c024f1c0ba80650c9611149e98adb27621d24491893d07f612a49d38cbd16d624e436e84c31269170e56d81750b2a192c33a93c30ff2211487f8b4c8b2b2654325859516ca104c57c8175088a4f4c0658f2d16091656325844527a6214430093c70c9611149e9880d02ea00640328601278e192c222859507f64f4c9d887490abe3bec3fb87f9106e21142e1893d132a157c2e1860102ea2b6c3608b490b1a00fc9c2818705421b549d38e408d83157c2e1860115b64d6c2bf8b8b225239049df8b568b8718040ba864b088a4f4c56d93b1035a24dc5ab8b4927664efc0308e6b171639045c485890e1e19cc2dd45958c024f1c0ba864b088a4f4c56d93b1124624dc5c281ad1d562d220bac1750b2a4f1c5b945958c02192c22293d30d8220fc2ca893715c1165602a89950b2a2be49d88fb88b2b165449d86c9132a)) (q (ReplayFast.packedGroup 6 0x1e6406a46d1895a14b220ec41d0edd1b36236810f09411b0e007800d263d198e37c86f30aad1946256914e89ab1354296463b8676411c7288b628c6b48bc0048efc8c07026493c90bc8be70c4c82e45c18a421daa2dfc33b061a141495c458186561d722a4c51d0a121dbc20e877089c3005c0d4803f1cae061a109c20304260c22266c01f06dd12d61d58455102e4042257cc731eea10f223cc855216511a630d8556883b168c20e8e94887303cc42a8132881f033c723813885f713142ee873085230c143a382fb02ea0a5436342118062084414890a0881b157c2c3866f082e338a1cdc7070a861c021c1c03323360dfc2be8760811317cc044840886b30b4c76442ab8b32013463c82ab0b7d0b8e27e85170f050b2e0178650856b1d343a4885c84db1e3c05041bf806e4ca206fc87706b1036e10d80451fed01ee2828fe680af4f444ec402194d2015c5c3802116e62d7427784f300f6036c392872f01be12745c1838307620e8c5748b6d03aa00b416540db80f6015c5c3802116e62d74277874909e606fc13680db17060ec41d48ae916ee07548248fb50bd6257c25a845b093a12bc55c40db81b6015c5c38b5d00422dcc03d826d0ae613bc3a484f3208a2e6415a8b31094e11ec4ab426d96da0e841d18b7719de2e0a0dfc07b00ae2e1c0108b7316ba13bc27981bf0b3a2e2c13682b7093e036c20641bf80f6015c5c3802116e62d7427784f3037e127425380db07360ad67fa8ae9075a33bc5bb41bf97320b8c03d8057170e00845b98b5d037e0e0c15a440da1c60e6a1c1cb3117320c0418283b117122ba45a682cd03aa0a8c48c41bf85c601ec02b8b8700422dcc5ae81bf169a0e0c4aa86d51f1a1efc3d984cb17060ec45bf8ae887373d249d0438380ae2e1c0108b7316ba075457483b105690b8e02b8b8700422dcc238826d173211cc15ac4cb170509b63a587490b3a1c0206fc7250e5e2e642398b8281b7015c5c381d116b901ee02b8b8716ba0744492405780422dcc0ba8b3b0ac210345c183af00ae2e64239871300f60e0a02bcb5d02ea2cec02b81ab035e2d343f38ae880af036c5c9802116e610345c183af16ba1d2402b82e3169a4eb42a580df0e0a0a8415b85812755037e0108b7301b62e4c2068b83075e05d459d858b16ba13bc2798471093e3c5c773839b002e2ba202bc3af0b1605d459d85610e1a1c842e08b97108a210c3d98eff04da2bb47e58b1d16622c2406f82b700ae1ef408b8b4d08e21f9c8778ae881b700845b9840d17060ebc2c58b5d02ea2cec3a584ef0e9213cc2078b4d0b4e036c43782b50fce1c843858ae9172e11c40d790ef1ec620f2207c3af02ea2cec2b081ab009a103c5cc90e91ec63e1a207c04d02ea2cec0d583af0b1615842d193ad0e1a4e14754884305423bfc5be440d881a21d4574440d96ba036c39382e3169a01ec0108b730b1605d459d8561002e0ecc9d6854b0b462e4c6748b7707361334877439b82ea2cec3a68747100a202c3d988471dae16fc0f6866d0cde18d45c640db80f600845b98b5d09de13cc5cc887515d20ecc06d8b31094e11ec41d8929036e2d3206dc02116e621d457483b302ea2cec00b8b9900f6162c2b085b10e8e1d2406d8b4d081e3cec386895b081a0a841cd8f8d27562e343df87c70da61b3c3d9854914ea180c76b440f8766010457f440d80422dcc1d981751676005c2c585610e92103421c86d7081e43bc780816488734eac3698a1e881f07b42d8895b0e1a0ecc0ba8b3b002e162c2b087470dae1b44877880510161ecc3ff884702ce180c2df826b171a19b4753440d8e8e1d2453a86d514390e6e3a587470aee1afa06dc175167615840108b7316ba1d2415981b70766162c49789130dba1b547b590ee80f72d740ba8b3b035e200a010ca6916ba0e6c5c180db00422e1c2cf8f531f16438c5988b1d03aa0464574402181b62d74206802116ee0f145748055005a073c03d402196ba0e6c5c180db02ea2cec2b0840f163a00843d988450f6a21345c88b99278a2e4c234842d08722bf2234c58902ea2cec2b085b10e9a1d1c879895b0b7a4e943369057171910e60ba8b3b0ac2102c2158b8d03de1842207c1751676158406d839b170613d42748d810af21dec5c6840b081e2bf421f81ef1e5e1ed442686110d99103e06d877b081a10b45bb83c515d201547db440d82ea2cec2b080db07362e0c5c88b9916ba13d4274840d081e2cc421c8021163a36042bc877b087e3dfc7db813d15d203fc00b8ed288731ec43d98837108a3d348948b4d172e15f49ad402182ea2cec010874b0e8e059c136826b172e1cb4799440f87362e0c06d8b9117322d740ba8b3b26be123c2a58fe11b022e5c58e91291d8209b2206c87515d21034598924101b60e6c5c18d810a961dec14f842d1612031c57e440d87363aec5c140db87362e0c5c88b9916ba2db4361887515d2036c6778b87081a3aec598440d8b1205d459d856d004a14f408c8b1d099e1c342e088450ff21ecc1b6911902ce02740f6826b10ca2bf206dcb7710ea2ba43618b6d07362e0c5c88b99158e1d3439e87470e92264c57e8663125a24bc21c8923081e10442068b8d041e439431d86392216240c9af85770d022e1c8388b31172e2e4c43d869122521d8c270884301b611e4234443996ee1b0c43a8ae91326) (ReplayFast.packedGroup 6 0x28c177502189722ad280fc4b9152140767448a7693ab283c73489d498cb0154632501ba60e2a8425c90c5145540669a69017889629da808d01113d62bc44e650119d8a39145154adb889628ea498c44b14f50a969a98883104a2b6c498417f82fe0a9255ec53109722af2806c00d000a04027d4c1191a012bfe0358908954b4c0c552481783322bfa155c0250ada0aaa40ac79522bd096e04c81b0825b04b412d80de8cb7196c40b909909c644e437386e1102a3b6e86492b0902b3ea476d47d184c63de2177c0a9002105860af81610ef907de187845309f6027430582ef2042136420d88150f161f440fb42ef861e20ac41a87cb0f1607de0fb82ef22a507de04e860b03ed3f8e34e8fe288d318b42344b7985a205ac12e8b7922f53fde1868e528a870b440b5825d0a862de65bc8191246244d2302c5b50c0a19ea7b6c5ab0e153a462b18f6c8a03492c74885008cef182c33b4ff58a9e409a63ac7350e7631d45ba4e8f926e3c724cdc4fd0a5e3a3c83847bd8f7a10fa46cc8d9013a026c45048d99336026446c4fe980fa2f5a3bac5df0e65193632688530ee93b2e3a58eca9ecf0cb4057918106123d9c10b4fe18df63cfa566c45d15993f569ae8fb69fa713149334a0581e628127e5c34f029d3ed603692d49f4f141c22b8acd898a2b327cdc2dd04a53e460368c189f1f0fc42d491969f0f14f461149578a7a37ca49cc4fd12ad21e6306809d10f221ec40888251272106a72fc33d1cbd0446176832904ba0b4c83281110d8647448e487e2843f0ce40ed821e9ef73a3c9bd4869897221a21cdd1a707353dd68f482bb259209a27b6cfaf0eee21227b5c25d026d3d8e3738b669eab480c14a862f1ea9394e19d8e5320cd045e316865c81cb039402e811696d72dac2974b9184722e4243bc87726653b462d48ed09eb315f41bb4f458c3e4e02768c39d1dba016c81b46eb8dd60bc42758f571e8a3b4432b865321924ac42ab4f5784ca43d27a9c6ed0dc6155a7a6c653102d3d2629190cd029d211e42392dc9e87029405580109e7715c42b78d6292af18244ab45c18cae17024ecc46d021e03dc817482789fa27644134f338a4a10721c1c3310a220e0c489803721b60dfc2bc8d629e5b1cb43ae4f198806155a782c6b10ca93bf602f8398853f16a414f4cc386f20ddc0028cc29df742d46f9485590aa456a773c10b0fbd3b7e0e881cf07f53b5612e921a8367056c0d94ed3a6ba42fa437c50710dd3b261908f1489c30a8c2704ebb9e6240e2754c20105053a9e8e4814e9d43424c14e4e9389724d2a743c5310f32430a5bec25d05a205b40c880108e370974832829d05a23a1a06fc33b0e82076c18780de8c873a247488b7c8a03140456d41b1861a03cc90440d5805e4afc07e40438b7201ac8188679024e03540d981b10e361c642f78643008615ac9e64e8989f62b6a741c30f269d10761a383250a1a107273fcda905463522739c1df046d21de3f888250fd221fc19d851709fa21dc86b4e7188a642e24fac9f501e6234a63ac59d18ea4e4c428484f837248a240dc6910e22206a3c0c1c518d101260248f8e830b212442788370f02061473f81649cdf146c1ce4d5f9abe39bc6d581a9184939be0d781ab17cd027e04f91df22b52cbe8558b2f1c3e0efc60c4e579b3a35b40d48bf69c9b37546ce81ab1ad9392628d84c122a9377627d934915b5365e22991ae9b170c9c2a142bd9d264d620dec32503790ae615e82b9061135c678083889adf1b9413282c69acb1cd40dd873a90d313f43548869104d358e19893449ac315c42b7875899b30a2c66c49598012001408b4957863a459a487c90f112225644ab8ae995d2433a4a0c515128135761888ef499830b4c66042918e960a42109c175042529be1d88a6e8c23156c3084a59876e2962693c5872749348e33e92fa99df00a480246cd8a461b32361c0090d8521460e9885099d315b49c440898852022259dc61d22fd2b460ba8ad0850b05d459d413f850a04fc07f4ce3804e494a660c349251d32f619c90a299734c6498a47df861a1f7a61bc17524792fb61699206836b05d40da428382ea0a0a5ccc32f249d2e5629086630edd2e4e2908325068e107620e875e97230cc473c8631015e46046c591648dd30d1c3744b8f89fa25425c6c74725a5192e19d864a971709641394b89a3ee0cc40ac4b7f86763ab25bec31722752db6284853e96c71d6419586c4963b0cac8bd4b0788de3e52580ce4923e92bfe1a482cc95db21548fa4439862210e2574c7a710561942569c34b24ed2b1e844853e95731a2410b4a75a31208bc81b4a698cd61a3252ec337160d28d628e9154943f06ac5694a19862645f43a949d99d1e12aa4c9c4fd2421256e6118d49023234624aac50d256d24be27e852c925b145c3b34929813204ca436c71710da0d7a492c32926fd248e27e905e92330c3c04c843892271444580490386b621b438c48778ece19c42974875876e338a437c4570a7d2196284915508b61894831485d862e4ae2423c87d0f164db226ac4d506bd205e30988170ee2138c2768e9505f217ea40bc2f505fe3a5427385fa8b831be42e0480b8b3e3e82401c45313451f1e04e809b11511ef6231846507be11023c7cd3319ee04645f7478394de2fe23b5c00b000a02ca3b1c33926011cf60f3936e8dab))) (q (q (ReplayFast.packedGroup 6 0xcec19f89d4a04f2a544e4901a90773a9c6e640918a4e038415e89d90a46050407c8091098600843bd9027029a117c52b8d471bde413c0f181e11e36102402d804f00b213dc7018c191b4a12141d38e2700d620ea827cfb11b99409e04884c30a4e117c52b8ca119aa031c6b2cc191f0a3732048c523057a03849069307249202440a6902700b6013c02c84a3093e1b2c37684f31aca0c0c8d0817323ce4e4c5ee82dd123a0a9454a4d6581c20af49068091029a409c02d84a30a46276407c89d3065a0cd410b92d91ac9409e07089d901f202440a68523057a274c906832d1e360cd47938d650d0e4b6480ec731051a1ce26b2c25305ba359419686bb050247a4319433582ea48d2048c0e101f20af4291814f05fe27644e98cc7012249fc19a9249204e2a5428b901d203620a4365887f09461d9c1c9838f00aa18fc2ab8ff920da17ea813c523029e0cd40fc86cb152a406e28b91472039024604881f9080e3d4a663c2ff05fa479c8eb8f9a857b03844ec81150226052481482bd2092406215ec2bd091e40a40a380e113b209ac196870d0986406c0a284e720ca05c4293845f14ae361c66a8ca11c06031c60c802d00fa410c6f781a7198e387a80dc523057a123c2489045098640a40a381490226045407089d9065a03e47e48f1b1f620c2413e912b042e3fe43438732964742bc52c8b231bbd3d867b082e505350af681480e113b2044c0a49049057a045480cca9520234074805882910fe409a805d0192035272619d89c8857b0cb4070902913b2044c0a481472092413c0a284e720ca045429182bd20222a5215ec9d92052139c832817109ca0454291832d03be08f411c8217057a402c11b5011a03a20a443f85170a4e404456d89c90eca1b2c851845f26d638624e4c3411391428e196814509ca428c24e5011a03a20d43c59010a14705c4196814509d249241c690a30d76155c8d081e304f6085c39c86170bc2094a851c17105361cc416e85dd04a5419608990cd1e360242827d24913b2044c8148115065a03e48e88f1b012213d42038fb1061244ac8278f5327261cea827cfbb0e6e3e5475b5049922603e48538f1b05022e32814c0a3209d299e2278a669ff3149c2338a5b212d3f16763802907ed3e562e585d70aad3a9e2258a7e93a70d3c75347999ba634dc08e8bf68d4311ac25040e181c22a52347c453153d0d7629883198f32035a134c2291f89099e70c8d47023a30620d2c5110e8e0cb45c6821704d2186c2358f9481c340a48c08527065a44f40d2835d0632053434c81df04ce133c1cf868f01c20c2411c82e716b91a3e8c0840b03da04047638029006a08e411482e71cae36ec88b8d6c84cf077c0a69181015e143c291832d0d1e11b407082670d9a424c24f83090b5205d42ab862f042d1a3e8c0840b03da04047638029006a08e411482e71cae36ec5fb8dd31ada0ef488b43198c7a02bc29185271e62053c17e82ff066a42fc44186cb0d421a3c25484cf209a18fc59d831908da129c1e8838d0796473c21e4319a17e145c296882910fe4604057832d020200d410b85fd0632409a347cf310d9a1a3a441d01f22911a3e1709181015e0404014920086bb06948149181201a149c89e80af0a1e148c196835d098600847e4888321261a3c0a6869903be08f4184846501c204047638035047210f4114862f1ea6129c75b8b2f17ba249a347c4c30952148c2938f31029e0cd41a790bf22924134365868f094d220e278846d1d8e47bc21d862908c91a3e8068fc907323adc2a9854b0d8e360439982df048e1194597805686bb06948149181201a44f40578523065a1a3c0a6869903be220c0808035045e085c59d862f06ba3d4c7e18ecb0aae1b1c2cf87309107460480680af0a460cb423680e121aa0c241ae8175042d1a6680692c91ff11a3e8c0900d015e143c28b8523065a3cc40a782ff066a42fc1ae821720ca00d43c086cb0dda04043b2846d1106424c24f88251ea60e64297939306e211141fd435d8c5e18747a984a1094611ac36390aa834b40a48c080af022a043c0a381010052428c2919029227a04540a481472302043c0808ec7034a12a408284c3230203ac28b90bf0a5a20b441a87a10f160d7482441a5a30200d401480af034a428a18cc33b21ae2a4a0d2d181201a02bc287832d0a4e0c64365849b092e1b8c376868f2126155c3179393087a085c1fb858303be119439081a513a642fc1238e5726d2452218cc0af0a1e149c18c849d1f764b6c8f7843b0c5218bc30e846525ce155a18cd181201a143c24a909321560c641cc85530a961b1a18cd18122561a8c057850f071a0c642208699239d0c660578517065a13d418481ff087a111485690bf0a5e20ac72a8a4f13e60c643a950bf89fa2a4a856d34d152542ae39a873125760b7a851c2e12401425e60c8cd5018e3282849d0d1167542260898147219a41a678d9034a0cb148c36684a11d8e47ba831c38d0aad295e227844b14ad417622f878ea0af044c0878f1b207d413e05490cca093048c0368a38a08b13cc9ce8020a07f043c19690cd0202028c0a284e701210d7619d933306ba0c34500503d815200a44895039872606542d7503183c6085a7fccff9020140a68148a408d4311ac350502f801e11b47ca502986be1fc4412901ca04f29147e38a0e85df) (ReplayFast.packedGroup 6 0x187421f83e108810af603e80631fd6067c2d0873284fb085c314861d0cce094c7a985570b9a40e207ac0e1009609f4924852713b2053413c80f484fb1ae473c427985da4604057850f065a016c8e88f1b080a0cd410b86290c5e18742ab838d0427119406c40f581c2276402582ed029a492429180af2112274c8c0832d042603d478d8f270c5218bc30e8f9b04a63d4c2ab8cf1208a1734184912b0e65084e8c080af065a05cc13e821323d23d4c25184a7098647c207ac0e113b2012c176814d2492148c057908913a6460407a84a3093e3f0c37684f109e60af417e8279225647cc06842fd865a47a48d08f950d761f5215ec059009e00f48c080af0a1e102c29381ed057a03640688465234219b431486850d1615645ee9369030b381c6c68ca71b5238b4717801d0b3206147d740f581c2276402582ed2492148c057908913a612a426182bd01ea1fc44128531089e299c51b8ee914c90af602c804f05ba091c0eb86670bb2173459d855681eb130c0108059009e03844ec804b05da05349248523015e42244e9832d01ea1c7c39382970de2034207ac5270a46012c05780e113b20bb484491810a1e129c27880d908ca1a2c5ee835f1239036621d913f087d03461818f67012318a4129404ba02e149c04880d10a460af407089d9009602a44e980f5060e429c79880a3002204f404980d902d6336417e838f00aa417217ed21700c6019480f835c81b3429c35a832d01b20e4c234907281b3148c0a782fd052a1ad479884a301b249847c2806281eb0344048852701c2276402580a30152004429182bd0176053402d804f00b2128c24f84f308d603d41c190a70d7a1334381859d07ee117c52b813d070a3aa43c743858e061674049838503ae09ec7bc44cd84ba1bfc8d043858e0642dc172859d17ae0fdc9b440f58a460af406880e113b2012c05180a90022016c24f84f30176024404980f5065a07f48bd40f594b6404481090b681a3024429380e113b2012c05180a90022148c15e813d065a133c1c780d11e62053c17e830701b205ac10a907281b30a541728073036e018a068c0d90a4e012c05d84a9027a050c04982bd1d4e0344229844b161629e2068c531105e1e5496180d081b3012c05d80910952024c52d90b6812303844ec804b0152148c15e89d3027a02442618d830a8d024607082bd0096276405180a90022148c4e9809100b6128c7e180d881230cb407082bd009604f44ec80a30152004429189d31e62053c17e82070121036636590268123149c14e82950e561c8416e84a3242e0e3c02a8bdd08be295c9b48e1880970af407089d90a46024402580f501b10a9636a853081eb0cb40a284e9122608f44e982391cd205c47b0916481b30244025891314b60cb40a284e909ca149c15e80e113b2148c23883850952133c298882d0f0a0c1c0a6926301b20f441f583e9094e03d40fd917b203103d6365852708c6498c196814509d2244c9838ab906063c6c14e80590d464a1c5ee871716f22474152895e81b3244c52d832d028a13a468a852714b6351c06c8ca1099e09ac196813103da03d46c381fb22f60a0c41d40f58036402c6f78ce90f6e1e7407a43858a46127c25086cb060e016c81380c503c245ea183cf312031012e29380911106133c29182bd01c2276407c89d302820cb4495814d19aa012c2318ff906060c1c0f181e11e36102402c84f7090a0b3480c404b94b6149c267839f0a46276407c89d304d607b42388d4719422b4c6c3801d099a32e4701804b201637bc67487b11dfe0e12805c37f2016152c2a6866b1c45133633384cd1c452b4e0b5828914c22b4c41dd011107513361cf801d201637bc2b68ce90f723af4266500b873e0dfc1f183cb07ca156470f8e03183205a42c38f0121dd33560a681410e8e0e0c853904905021ad435e91a119aa3a9e585846299ab013c02d83f50b92173c129492b81223cc480c85270a460af40a782ff0122220c267839f01c2276407c89d3065a0e0c85387bb0d6a085c313846908c6199c129838d034e173c1fa900112562c9622989d5889629e2495ccd51c46380c4318da49107149c29182bd01c2276407c8091065a27540a6892b14b6220c231845f164a32e424f84f308d63a9c7fcc33515713a9e1818f1b009e0fdc2e485d3234132e607c832d00b60e3478d91a7066a2dde8368216964b149c22f846314b64c1c1bf90db1afe0f7c1e483e123ae472c251824723561b2c5ee891d054a3a4c4af4a5b88962b6c753901f1dd229f2441d30716ee386498490210676402c441917b0d963c6c02d84a29257149c3a38383214e412414087bb0d6a1af4146805b009e01648d084a30b3a0fdc0eb8bd71256117c52b8dc493ab024479890190a460af40a782ff01c2276407c89d3065a0e0c85387bb0d6a085c313846904a6149c23189d514b63fe402b8b251bde410c1dd8e1e93ab0e342e783f081230af407089d90a4602444ea84c31972406c65c85478a4e117c52b85471a29406e4e9823902e201f401d45478a4e117c52b8def04d6406c02b866d1b9a1c34397872d1c3e151c71240578cce015c7114cb9865a42d465c501b94ae149c22f8dcd05ba1cbc03e8b2e93ab0cb4048814509d2139407082bd0a46435425086cb0a4e409c10c823d08c627547538e191a2a046c6a349d5a036)) (q (ReplayFast.packedGroup 6 0xaf6293804b01b249640408463057909e61c1852704f2133a15ed259057a14c441687a1105e1e540a1823507060d4c135852103da0bbc6f48dc51b420b940d3816b1b0e33a43d8883705fa024c814813d1a862b6468842fd8a220cb448980eb028204940248e1685df496415e838313b2050c29384cf05fa40a409e82ef23220e3c3c783f503a20b9217ec531105a1e84489827901d6497481b4279865a14441a989130282462429087490176058c24484f708d609e41fa8f3b1f2e166c0c291a084f3019415241638bea4b2a0a0c6f30df211a4992818523d102064ec83530a22148419680af230218c473c82ed2112058c35e903703c60204331830481b3407c0258ef30282036413c804b05c23cfc17e901726950bf637c86f306a61d240579181047a0da434c81e1206e3d24248802917e109e602585271de60b8413c827d88c6405c6e642799e7e1be43798ef306a61d2413c81df06d103660a08b6f0096050c4ec83530a42149c17e827d01b20e1428780af05da4224123903705ca10340408304881b0cb413e80af2302061412382ed047a050c11a89d906a61d2437986f91ece3c6c8d0919102e603d49958bd70d462e3c48d8a1912b90e16498934a82870d4c290832d241e1bf47988543022a2c3407040d982822dbc17e804b0a421d2405c8f3f1de6194c365866301b20e146be814309ee12146e9824705c90e1612382e501ea1a8c43640d980963cfc05c86530cc605cc11e8ef3046a1bcc32b827d13b20d4c2908749015e0bb47b390891e361a0c3429037007a464402d934301b10bf602583530e9202e479f8ef30de61be442f830306d2275417e436981423d9a0a0c04b02820c1c31e8ef305c2376a183ca4d1e7a27ca15ec453089628fa0a0ca45057a2b6c17e8531105a1e143d0804b06a6050404980a301522d3c7a44141828209f61a986170c462e520a0c32d048e09f427381411e7e091c36586fd0de61c5c17286a323a603d418186630ca617ea13ec32d028a03ac13e42fd80960d4c29087490a4e118c05c8f3f1de638646e686f9090a0b9442f90a5230608e47cc42bd93b2012c1a98521065a149c28780af23020bb40759089206e274c04082790c52061412391e9057a0bf2182c4a70946432c27891bc85fb14842988445089e28dc21f843d09e20dc433184a6857b20b43d0827da4de247a13cc3530e9202e479f8ef30de61be488480a103c63d9a109c2ef1225067e1698ed4832b13946624185860645a207ac1732396475a070c25d05990286317921e812341a40084081a30203dc176832d0121012e196852301c2276402580af23020bb484489d301ea02040a782ff206a47440b180a100aa0e4c1c78185051248020c2c527099e102c0f682170c5218bc8308253203e178c23281a71b1a37cc597911682c718c473c87bb042d0286025918101c202bc04085270a4627641769089029e0bfc81a91d11e6203d44e9832d014205ac0b184cf00fa485c0314163809646040708527065a02bc4ec82ed2112148c4e980f50102053c17f903523a202840b9816b1e62143c0b1820904a6116421f843d09e2127c2538f0b24c2018a0b1c5530aaa11ac0cf866b093e018c1f791db04a50286291814f05fe085c314862f0c3a094c050806300e63e148658e9b26a102860ca81b70aae4d442358697094d0206070804b05da149c4ec832d029a0204048c05b04f23c6c8d340818a4e03844ec804b05da053405d80f50a4602bc84489d32302143c205826b065a04c40f68471012247448248f1b010210148d383351e4e18a4317861d04a6155c0d38585203e02841cf821281430c1c15290b7002a02843c687911dfe1ee487781631b090246025913d01c2012c0a69181065a02440fd833481a347bc24f409181ea0164027803d01c2276402582ed029a02ec29180af2112274c135832d03da11c406c839f0122154c2aa846b04c2469c335849f094e12a437b8697052e0b940d381ff048e074406883dd060e380c6d28599060903461cf83f505fa111415290b7002a09f440282bd1e2e16446d740918a46012c07082ed015e276484480f5007a013c02c80d9073e002c0a680bb13a64604287826b03da11c404881a716fa034425187030b0a407c7038d8d194e0e2400e8f0102c503460d3839f007a09ac0f684710952034438188570b0a16748ed81d7030a3ec40ff82fd07ba0c14183c453153e2a747748a42860b0a9485b8d871c0600546b8816285fb0e7c1fa8445054a42dc00a827d100a43bc15ece0d1c1e379c2068e1084fb1fe43d981631b2a0da46bc4185850a2bf45a68b73170e007478b8f011dad034625384f1237a18a4317861d0cce155c2e785ae812302bc04884a3093e034427984cd0c5e0dc48f74091a30202bc2878091090a424c06886ff2486155c146862f06e245c41f4843c81a30cb494382e5052e0c140684091894e13c404891bc81b34604057850f0816149c0f684cf093e13c406c84650cda18a434282470d1611045ee837d26d215640c240f58a46012c05780e113b20bb484489d32302143c92480f5029e0bfc663903523a209f41c7839306fa155c30e8403088109f6025918101c202bc07a852313b20bb4844814f05fe40d48e8832d13a6331c798850f249209f4149816b05120af426184a3093e485c7a984f100c6) (ReplayFast.packedGroup 6 0x463c81b8491194e38b420b8df28aff14841a3876f0ebe168c77986e9064a1d1c3db84631f3217dc70c93811c420c242488d7304f644ac579857f0f1d11062eb85ea866b0c5c220428f851e0cd20c2c32703090d0e1a18ec8932b015c54549858dca3d5a4afc3cf208121d62af88748c070c6c30144a587761292404c3a1101124c67a6832b1076431c272875b0c3e432433191c68097012c53b485789fe3572025c44b009520ee19590c70eb91d8e14e85fd22d518364cd90710c1a13647c1469b8d362ab2025c7631482012c41d8a7f269a29f241dc04b14822c7c42b404b8ec62904025883b126225844f389e50a2e266a498c4fb1262257c29785170f2124c65518e83134d20ee0258a410ec620ec4b087f313c920ee0258a410ec60ce441d831312622c7c84789a492bf20d43c58ec490772c7c41d495d934a2a844ca88e2926312e49bb476394ee012c4988a4109f61d8c4b08e8313cd1d8e27d8763009624c4520833912ba145c29788350f1621cc9b689711d2648344d2495d935202745b48cbc8ec724c452087630096235427f8a7f1d06265a3b1c9311482012c27d895f09f61d8c44e8e8311cd1d8e27d876312ba26a24afc8ad13ce257628b8b6a92634a04988492b86561af43ad4873861e21ca48fc4b90a2e2b5a48dc8dd12363a2441a878b1d2639144c2491b9d26267a46ece93137522be75684fb13660c3c04e91531dd61fac26c880f083617f483988f2910729145248a0f2612431242bce9314f520ee7498aa08f770cdc19c89ce880f492435d855683d3101c0f44791954626a43f98a7e8f1b47444894139a68204e238bd22b0e2d0676843819c8e070d946e944e1805a0dfa1efc1fb02e63caa13ec4c303761cd20cecf31033a1c0a0d0c38d0b961bb42d740d18b2e138202bc04b0476015a037c6530f75015e037804b049220ec13e913d00ae0c8c291834502a23fec3188f31029e46541b281050226408c6778c6901a21e4472688511b9903466348f550e2d01be441804b049220ec13e913d00ae148c1a28151001222bc931863110ae0d940a3878d01a23b346768b0d210e3d4402c8f4f14c22d748428f1b0342128c2a584a91ede4c745a1806e81a3121472b8ecf07be0fa4104820701a11e3605d80fd0f1a0a94459cfa91a6d22be1a28523029e0d940898091015a4802441c04b0492028c293846510af0d946e6483b848a012a03ac07506e60fd23eaca6d1c311bde37b84a2871716641c547bb868e2e523dbc6672212427237cc1990df11e463c687908f3b254c86289168f2314c441687a1101a04923c6c4b9129d1dce1c6859d09451d2e2718f728e2f3efc634829a8bdb153c2f647039e6248647a446f98dfe0b2237bc46b0e051b568068fc88d833ca424f406f956a1b0458d806e8d8322cc47b869b96aa2ad2037ca0d156a2d544e34057809608ec025824900de130c02586e9048a028c293846500fa3e4402b4009801e00249648f488d33187439d463188a62a3a317c4e509c61b0230ec3f10afe0fe22ebc6ed2726179a2bfc02d26c112166ea8bf7035a36721edcd871b8e06ac6cd406f80960924374866700de1214291857f0bae0f6c1f692db1f2a2cec31745d78afe012c1a28485048a148c7fd814f04921ba403785270e723c7c37685d708c602843338dd70c3a2a3a2ebd005093623722bfc04b04921ba4333806f090a0d1429183230a4e15fc2eb827d16763e547a9874b25b61cd41c783cd1d721a6c1848f7903fe10f213ec52700960924242827c8c5f2c946e6457f8a461ce439d8f1f0dda18bc0508b3b0aae3d7c2bf83f7071e126c793814e8c5f148c23183fb07f215f41bf849b24c6053a311cbf72226374a30ecdd90cde3752037c04b048a092437480a30a4e119403e8c191c32015c03793688c2f153c2a985e68b9f347c25145478ed63eda2a1c04f19d513ce78f8aca899b344460881191a8512161b2804a8883096473a440d878e0eec5fd4385889e28da1c1c3f1005a0fe2182c52121310bf61938e6c85df13948ba42bd8d76174439d42798b5216741fc4217952a2a447e38a2684270cdc19c89ca834b23b483388ae828742344e9414189fe233208bc6c70e61036670f866f1c41012e0259310812302440538010815335ac83082168103327c60b80c719a5012e0408b1f0095028e229844f14c5020680f804b06a60364040814124b21444290874901462c9481780a903be045c81b8f31207e40a40038913006a069208bc0c3022e084a0a0c61b1ae6358a08bc14706a6077c5c68521045e29d49079078815314c441687a101b2012c0549037020a40a473189128153036404080bb0d322d6448940a3a4b202bc8c08b911cf21a648608d73206e3cc4332905705c2462481e849117e1020602580d90146407c04040a393b2148405180a92052274a051c32d06a6077c8d38749243a14444898141030a045c8c440818a4e012c06c808106a6050c04980a301523d2405d827908a642da13cd25913aa02a41a980a31e9202ec5ac4143857a012c0a182350a4e036492c808108c627641a985110a421d24196891301d603e40a0918904f204140898147219a419478d840704a60cd47d886650ee6075c032835f24ca1fb213ccb6f0286496451789d5206e0cb42888353122605040a1823504f2368470b82a31a85))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6485c8981095a145c04d90b90aaa04d411f8ca10a52329a2aacca1194e092c294cc77175a01ac48345018896145c0d280b70a0214a431c8555133622722aac645114d14a623381a5048612b429488e5211e2272294c5170f1e20cc45a45018a2e140485c89b0834b112c11d84670492145c25684fb0a5220a443f8fd9034a28bc5aa89cc834b119c124855509f6069409ac517095a13ec294882b0f4e20a443f913b026a190c17480eb208e15fc5038b55138915fe167825d15ee15fa2aac44b0476119c124855509f6069628b84ad0a5220a443f81a48aab13ec2808aaf16aa27aa233c04b0a4e112c4ca80b711b232842318e89105e1e5441587a70896265412580d715fe01ac8ad888c87fb1a0483943059fb2230a152ca4720e2262a134c739058e0b142ef85c723a907de19d83371449012e0258a76834301ac152419d9e62045416a82688097068402583051649012e0d0804b213e0ff40ce846703ee3a4c54d4467833a015c74989a4833b068423392810339119e29383fd08c6015c05b845f8cce32821fec1a1060b0c1402541a188960ff40d0846708be07dc54f446787fa13ec8a241a187fa015c2338555034222bc19b8a2c88bf015c4d941a18aaa117c23383fd00ae012c2938f31022a02ec06181a111ba02743cb455588ce117c1fe805709f63a2441a878b257a3a0c2aa920d12e515562aa84fb07fa3a0c02b891a8aab13ec1fe8e831d1220d43c592bd08ce117c02b804b0e3625c2233c3fd00ae37743c8445fa6ea0ff622f8b2508ce0544524804b08be06742338901013a14440a887470a460d3c27d85271d1220ac417880f0f2a457c2aa87090c16106c20c80d301ae3ed41fe83670176019427b926b08c611ac787891d1d1628da384c151148515560a8874700ae012c1a784fb214e41cc2bb86370aaa079c7b7888288cf117c293846702b2015c025823f0bf2145c74490b9105e205444544d9813a13ec85c915b09b21eac3d388111056106c298860b0f59119e0ce845f0a4e056402b878d1366015c05b889f1d1220ac3d3805709f6149c04d864322763284174846712e64d5426186cb0e111e3602b89b300ae1d1c02584fb1d1220bc41687950f921e1c3d087850f1a228c10c88a510e2010c11f888491473a24417879500ae13ec04d80d301763cc44d2891f12fd1e364da88a316b6247c4bb898304633cc408a834304622bba322c09d0c8a32b20cec45f00ae18e4293878d02a223f404e819d14a6182c5a048fd8a4e015c31c898f1e4626423c6c52700ae02dc3c680ef813a03ba3c6c057016e149c31c84630df338846508eb30136181c453445f91fa099e0a88a4083430cc428890d30de22ca485386590df20664944872d0342117c133471b86623cc406180c1022a148c1a789d904ba1c6c3c691d101c2274c7c980310dfe431c14e490182a2015c4c648fd809623e6293893a90270d2478a47cf9f7e4a723dbc09d112d1c6e3a383310692097418481e51f2614440cc8197264a431c3c691d10c3e1c6a3d6c4b9158111267ef915b12f109c622482710f9e41d2364d285002109c627d8825102609c233bcc9b189631b463e8ca3192e16641d281ab205519163058fda80df130c037460d82561eb4859452188a629cc364404b809629da037c6f105aa2d4a025c44b00de1484025809d13ca067627d860c809714840ce805700de012c4b2896720fe05444494521833a01bc02586450a421ba433b908f15862cb40a889008cef1ba402b89b9137a41fc0a888a88a43012c0a8804b00de06743db908f0c8a015c31c80b70a4212e455f8b2d11f9148604e908f09f614c485b882b105e02ec3d387872166240447c8521068e40dc79886770c16467c10d8c7e8f6f015c3db89b090f312e44d747b782a21edc438907f097226d2438c4b911491ede298882b0f4e271a322c05709f6145c5aa8645211e42e40a888f88c8b26dc28081511145067602b806f09f6012c0ce88710dd219144f687b710f225a2438c04b00de015c0ce896110e212e44f1487189f614c441587a71caa42cc8388151116919160ce804b00ae054427d85170a5e1914415478f912614044b3419d833a01bc3c7804b0dd2015c4d4908f1545067627d834110e2012c744805702a20d1405b899f0cce02ec10d8f311902092c0ce49c7a496227a3c7c78f02a2012a3c7c9c700ae02dc037878f00ae272e3338ca6938f148c025834500ae12a429889c70ede124481b80bb133d271e254853100ae25748ee899f905e1e5433380d292bb20a443f82168f6f27b483889688f1f12e44ae475f91662fda2ebc5d708111c2635c82db0e691b061b28e56893b1b0424e45f989f6112c3e388f3136642cc85c87ab09b2204420d860b156101be225804b02a2015c037804b016e17e438484fb0a2e14bc417879510561e9c02b8667134242cc06b824b00d62222384c7c706ca324a34dc09b013a224a333c09b013a22722fcc0b709f6149c33384631c4632842fc85170a5e20ac34d86458f4e19122fcc5f913cd1a6e41587a709f62d54470915b134517e62fc809d13711916456915b12c117e632288e7165a26a22ebc5f9061115fe34d89e880df112c02586e90a4e015c80f834700122e4c28880b70a421dbc379875f0b463bcc19287470afe194c498806f21921c247a283091ebe) (ReplayFast.packedGroup 6 0x76c18d83410a2e1d0433684ff217a026430687a50f56180c43f87cd0eca24b40f8858f0d2a191c2b387771092183c8f087110d250b8e1a0866d09fe413428186470c920d544ca851709fe14b44158e550f4e04c485d8315063e1d4c34882e286ab13fc1a0904d0c92191c28186d30db21b7428b84ff0a5a20ac33690bb06aa0b8c1248a4685c7145c27f852d10563954826831f05c63a443a943558f4e04c418a8355131625fc190841a86b713fc54a8b57151d0bae5458515155242ea0f0c1e120690a9651986ab155501664ef805913f5067e22988e080b30164152913d01dd0166077819f1522016425c8b6f151d0166152819f26ea2a44288832b0e8e0bac312927b0d4619a425c8e9310da11143658217152a0d2c8bd9159236a2a2c21f89d9022a3cc47a1805901c10d564d2917311c50c564d390bd11c90a960cf9375054a265428a805706720c52152c339054a2a2c28a8315952613f418993031de90a9615283290672012c2878a930e7e0c4c76290d712461fa43f587f10bfa1a8c3e58825203e24bc29884dd088a2a544d0874906a6076c3f08257061246d421f8093027a3a82152d01f1dd22a4a0cfc19f054a0d544e1419f854a03bc89e8339033e114c152835506b6117c5458515095a452c42b88350f16454c18a92811129117e58f8a0286b7145c729830f12e50a960cf82a506b6067c549893912c50d6e0cf8a9308a624e419c8eed132a2682152c45f1329067e0cf82a513fe2abc1aacaf901dd0a9607782a506aa149c5c48a00854b2be4549419f8d720d6c4e184fd033e0a9235cc35b067245e427e870d1d8a248c86b87e90fe221fc41282710da22a2c0cf8a0286b70d6c58f8a8b031713f40c5435b93a21ae4189870d21ae0d6c3f487eb10fe39544c98a2d0da2273235cc6b90dea0cdc18984fd0e1a2bc486b8a190fd2158c43f89e70a2e4a549a9858f0bde1b3a37ac33709fa1c3457890d714321fa443f8a950da3158c28b876726a6192432386cf8d22461a349c6930a2e1d9c32491868d732c7c54586ab8a2a0cdc18984fd164d19fe0d68cb48cf72fbc5f983b717d518e620686388ca30bdc825440d8ca210342804651876a0f041e18bfe8c8b0744173464398264c6c1d78c068c734d9c60845c1a36e4d8226acdd119fa047c5fa446389aa0d7a175c463065602e42e0865705d518b62fa8f108c17216c35545c18b8224c2302c33b25d1152619585488bf31bec8ab457f898a11746bb4555a1f62532295c6571ec5037e12c80de8a530cbc31685710ec114066f58e15077a304a27dc2e710260b9226cd33714e21e0a26ac5b9160912ae1fd859f07e50bae79f82eb0e0d119e012887488c73d3405c8f3f0cae1bd437d90c912550cfe07989f8826b12b428b833f0dba04d4269914888bf12b45b740ef81de29da09acfd9021604d2225d22322c50ffe90583fe889302644be441b85a63daa175c0b90ca6453479f83530e921a5c34f8b0f061207ac8c782ea883347440a243ff86561ae48a182d304ba187c309927d22c21dd2154c10d13a50a960c58a8a84e3145436840ef84e203ba0d2c32722f503be07784fb0096112c15481a515161454256852b105639541ff928105490ffe98881a581de012c15481a507fe0c940a880b70896149c22f80b908c619fc978913687ff2a2c28a84ad02a2106405b844b0a4e118c31c83ff0df1106627d844b0a5620ac72a8151016e106444e907111c9106604d8add19410ffe22590b90c890696025841914a20aa41ff80ef2502112c0d28530883305441ffc2a905d212b40258527016e13244e542eba33240da174c04b15150aa61548a4085b3042c72f42a9932a12b407785250896149c19182a91e7e0b649798ef1226e3fc4231875b0e3e386216cc995095a012c29384c91c32092423142a982a2149c1248463132a12b422580ef0a4a0aa48818e190e4e3732154c32309f62654256844b0a2a14ac4158e550f4e20a43ee852506a61d2420c82e905d6112447288e30836238430383ff05521d4444488c30d460b640b591cb22f511264ca851509f612b4225852b10561e9c9258aa1153a0ffc12289468837239447190911175106689d88e11d462392200ca0511d105fe19e817e87ff20b43c2882f0f0e16e473b91fd19990d762d1839a81df03bc138c04b04e22a2a18ac33910e64db44bc427189f6062e28a84ad09a905b612e82d102da04340c541a59056395415240ef948203bc0d241f58216458a0d2c1510096069405b85f903ea1f1c13882db192509c622585270a5213ec22487a71056194454b41f58f8e112c27d846704e209ac18a88fb11ea23fc4548515095a12ac3058e8706ba2cf4414882b105e01a4033881f0f96203c3c381f508361064302867b02ce0ffc20085870f623bfc3bb800322021b3c0848480862b112c26c89b284e3112c293850111f623d445f88a9095a0c543058e8704e2243c11f88b688cf1f1c225846711ea12b4743824b1121119e233915b136514a647a84ad1d0e092c487450189f61124233c7a71056194455e41a5889613ec4ca8515095a14ac417879511ce026c861824512a503be0a880ee826b1b7441040ef8a02112c23381a5016e04d405b85270a5203bc44e452989f6145c256852d105e1e54125889f22be222209ac4fb0a2e12b4296882910fe)) (q (ReplayFast.packedGroup 6 0x126c24b843507ed0f6e4ac83db085712142938355270d0f6e1b984c307ee126c39c435588a6251218cd10505350a2e94f92a0846b172c7d685a1046d0796517810b03c9018e1a7814f00c613b41e883cb087507962568a2f026a183452a405983ca04d402c41e59caa4c7455b835526ca22a202cd31d04e220ac3d384ad00b242f44c041a1a63a09c4256828b00b204d455b88fb0a4222a202cc0591191062698e8319034214ba023c889128a08d448240458e96053a00fc0ef04d6015c02382430482007c1ed852704d6015c023824302b20bb4101801f08e213249818b83065219b41a7821905420974409822703ca088c1128da9021a335c71780450856164c36581890f82214c52090bf15c61512215cd4908e238cc070847b0932381a1edc2e508610e6e28a8b8f0a5a20ac72a8751128d0ba653286ab1429011e02380ee82db14542178dcc808f09ac02b816d0446030c060801f08e20d3c29384c926062e0c02382ed261d011e0b6852704d6015c05d804702b105b6077801f08e209ac02b834f0a4e05b405c8f3f044a197c1cd8329064205620b6c01f08e209ac02b842b0fc60544255816d0e0a0ba2051c0a31c660f6c73f897b143646bc50e44db838a073c90944cf98522f1c6168c05183219d426d44239b9a032c66742e98fc60bb4238852709924c0c66b84231a920ba4267813d1a32374c08c81cf1845133e653927f018e0154611442397061f8c0b6850f0652133c09e85230846109c70c80a31dbe374a291c14b26423f9488d44cf99ae0ca40a28ca71d86031c61144ab8652149c12a81df09924c0c5c184fb1ba5121e11f8158889f0974190822715dd10c6238852709924c0c6e9442b803e11c4981852709921086381815880c70634039806287b7149c1cf844f27190dae11f931085d311c429384c926060b2e6a48e0708f638ca145c82b0f4e20a443f84ff216645044c38fd9137907268a788de826f22243d390bd026e242a00fc6b9003e09ac12180568343145c54a401f85d21ae4293801f154a1324381401f8d72007c13580570176011e11f8631008d007e798826b00ae0d3c935801f03423cfc248901f0c6238620d0d01f0c622574298401f8d7209ac02b8445003e02ec11f8047a03e068449f401f803e1ae40a8826b00ae08fc1a7926b008e407c38140479e6212a42488c771e7e0d9498e92150da1007e35c8321132a09ac02b850d003e07243ae908b047e1af435a86190aae051c023828b0ee60e34118c3f9070649b2023c6b9132a007c0e4826b00ae1434190875d028e1af484586190d6a155c11f85231e66054429384a9099e0e34023823107c60fbc6c884a709e210ec16592c4846309ac02b81c909521d1c118815106ca09ac02b823f0a1a0c843ae8f330e8e0d3c1148223061209fc1ed86d28393143479983210a4e1d7484586bd0c3220ec0e484cf0517028c3ea41c984d6015c11f834f24d6044c1908151071a07248ce836b249a0d9411b83030f9e12ac95041c982a20d942548dcd008f1a3c28b842e803f09ac02b86b90a1a0c84205834f0a4e007c0e48465073e1d7484586bd0d6a186421584310aae1b3c2c2838d1e92004c80f8df319ae381c0238389206620120e4c26b00ae0d3c00f926b0d721d1c2868321090e10840e4401f8a4e09ac02b8465073e030c35c874704621434799852308160a2c80f908b0c3210ac2188147107637cc6538d490db216141c6801f1c56381c2e291148db31dcc75c86f7093d0a2e293826b00ae11943a382310a1a3ccc19081510a4612a41f483dd07d61d74845842108624a148e4823f0da61b5c146828b00751b5e11484848da74c9c368c79d129d12ae1b984aa8d9f079481a46b984d6015c2938a8b00961a5634981588c1f212c3074693869e276417691c90fc63d2233cc54f0a961c2a334c3651a6d18368df8e448c07171c34186870bef34842ab4503890a39348e1929c89bb436429944db80464cba24ece9f09390d0e27f88ec84070cac8fb42018406080421e41f583ea221a02bc05713bd08d627f8234862b026c04c896e83c71d248c681e31ee90bf685d897280af015c4fd42f181464e1a171d37901dd0b3e44e8b5111c908d6229886a846746e494941eb82161b5c23e4059912e1484517405785c601640f5805705e20c84124850283d703bc292841d03d605441788a8f1342407c22985310a4220ac3d3831483d7054411a80b90ca60c843a4825d059e092c1a1823303d508d619082f10a4a10740a88365255a092c11a80b9263a137480f89a109b6095c17e44db83b642ec18d90bd0132136c3d5860d0f9a0cf40f8891502b63932217c8032176067a17ec3530e920c2411985f703d740dc0f5800725410bc607780b90a4a440c3018249221217d437383530e92217c0a88245126a450c31f82f1046a0b6c3748a8b264218c46e6931d04e220bc3c38a8f0cf216c418182fd04be03f4217920304fe1c5c304c485127d180e374815115161454256851191be42ec4d0450386a602e479f91090b46078c1cd445f81763d2202cc05914810b8e171805908be290226ec8c32466222222fc15111bd0d6e5af88e086ab395455b84ff063e1d544d9860915610b8e07784ff00b20d6c54a851705c64de457c8a45261242ec281898b0da62652171ca9508160b8c25689951342) (ReplayFast.packedGroup 6 0x7e022826b00ae09041358057008a08f400f824315f24534293805905a6018c03e92a90bba116449d869305da2a2c917926d200201dc05780a3095a274c05a8055010e38ac0d58da8810f13ac22c85dd0e5a1c9c1f291c70e961a042d790d880c7007c02c82d304d6015c022824315f2453429380870042018c19486931516131c05184ad1846039471585c70d160e546588e1905d20e12072c1ad035e36a46c68277044d021e00f805905a609ac02b8045047a090c57c914d069e149c2ee8459010e2a2c05181590652143c17680af17ba08a4115849904421f8c34683f5234e436421b819b083102be1a7828321063dc2043c2430d2901661358057008a08f400f824315f245341a7852726221a4c1768a8b010e01643f180e500fa40042ee845901ee1a8c35d86b302f21954726868d129602ba072c26b00ae007c0228243047a4c4417680590fc6021c3498329229a0d3c29380e50042131c15e817901f2395c11091a7261a180c0cd908081f3149c26393691ba503961358057003e0114121823d26220bb402c87e3010e1a4c194914d069e177422c80f70d761acc32a868d01ca43642428b5d0442066c98640e584d6015c1a7801f008a453411e824326221a4c176808700b21f8c2ee80f71516149c4a580e481ef0ca4399931f0cf205e48e291cb04c21954928870a81cb2be422c85dd0d461aec35986550d1a02be2fe839a814714542938b8f129614b441a878b06be244409a89208123139482d406384d6015c47c8045803e011479f826b00ae0d3c77180b90cba4e4c35d8b1f0a4a149c03182dd047e05bc8ff873b02b203e407b84c713a6473497b4063808a09ac02b80b90cbe0d3c00f8ee322f21d24031815104aa08941b44063803e3cfc1358057069e3b8c05c865d27261aec292852702b20b6c38b822b0c1101161358057003e01140438527090e007c293826b00ae0d3c0228063010f09741a7832902223e4c660406385a609745f6815906423e4c660828b052e05d4227405d8e520a6a022c40b003e09ac02b834f008a0b6c16e805d02620bb412a81ed03be02bc8c080f7051a3ec48e4828516122bf45cb8083003a15ac136816880bb007c02282db2621011e0158d88808b09ac02b80470472011c00f8af904d6015c293805d06521a4c176804500c617842e685d9098e0df439a870b04c23fd4858829880c7011c135805700ba0bb402286c323921f8c98f818d003e2be43498a8b095a14542878329069e149c39d8733098e1b2c6ac823706060a640438063020a024485f852c812309ac02b823f095a1454414881f08fa134c5208ae3054a2ada022c01f15f209ac02b804700ba1a4c54584ad0a2a143c194834f0d761acc02285e10b9a1c7439480210aae46c4201825f05023f940a28f43031a028a022c01f0d7609ac02b804700ba1a4c54584ad05da0d3c02280c10186088c8e88291261d011635986930652069c38680450e7238ac66b870b240a16a40c78e2f1c0e36a40268863100e0e7c77d40458fc61acc35d82ed0d260ca457c85270e3e131c048818f00890246194834f10b2155c3a68f93261e09fc8e640458a4e131c205834f0aa24a5c04884db07d60f9402240918b0a0e7c0d3834f03ae05d47588293061208942d783cb07a2108c267405d84d6015c1b58047803e09ac02b834f0a4e011c194869302a20bb4545805d03be02bc8c091a701d60a3c07b9165239217f40508091033608d4726823712960d5431f8b3d03c90176971804680b30ca406080c323a208ca023c26b00ae149c59f801f04d6015c293815901ca016405d81470452088c023805d03761cd408984a9098e2a2c1f4816c8227149c0c4873480bb007c1358057069e1aec38e872900ba128c54584ad0595017619092af18de0c2413f86c080b3039429381590642007c57c826b00ae0d3c02e814f24d6138c54584ad039220ac02c8113026e0c0c11b8235034600147be8cbb053504de99591c48227166c6918fad1ab2198439a83e907c614ca02cc6a300b10176072852702b20c8400f826b00ae0d3c089813705160c0c11b823500ba068a09bc0e5003e3eb473e813704fa256209bcef715f5044e072826b00ae149c0ac8321003e2be4394813702262a2c256842082270d3c089814b046e08d40d1414b8e521c7435986bb0606079c42c92a1230a4a5c2cf8fbb0c5e1ef209bc01f0d661aec1358057069e0c8457c822b0b36348c1278fad236209fc09b902307da0f9c21e41378d8224fa072c26b00ae039405d80c30452011c72687810dad03961358057069e149c0ac8321003e2be4072814f24d6138c276851302961ccc6ac8679238a04dc1308f6c8297007c57c8a8b263a09ac02b834f0d461aec359814b026e0bac38581a085d71a8c545931d0b56068639c84a90a5a0164415413784d6015c29382370606140c09b8355129624f20a5ca8b0a4e3a149028739098e46f404981a081cb149c0ac8321003e09ac02b834f01ca1cec399849105822564950830304c2481411b40e58a4e0564190801f02960b0439c82eb12b2039495042eb8a4e062626182f08297007c57c814b00ca01446348e4d11120d540c48099120d052e00f86bb0d46052c2938af904d6015c24283db1dee0a441aa88890856252c4a08e5d05d6242a215c34f1e921b3c21584c30e72))) (q (q (ReplayFast.packedGroup 6 0x10e02580bd00de2a4c02180570b7e090c5204043808602f425689950a2e0294097406f814a237a025c10300de015c192823f0086030c256899501be029407f80ef009614343ae86a3219e03cc3d487d9066a26040ae891681df12b44ca8527129603cc0ae89aa81bf015c192823f0952149c16a819d0476252c97080ef037a154c2a886ef03321ce43608f952085030e02b810300de08fc02180a5095a03bc959899502ee227c06f888a80df407c021c0a500864c7405e85170a5a20ac3d390cf014a010c98e80bd00de145c02b88cd0476227c12181348087029407780c3008603e428b89950a2103e607c8ae902d2029446240f995d2145c05280f9105221fc18240f9814a23349bc81128087030c28b80a50a4e03e493a804281f313fc58b852c808704dc061851701de029402b80f9028223a49bc8113105e20b43ca87c90f0e1e843c2819d008503e609b89950186145c077850d014a015c296882b105e20b43eb87950f921e1c3d0878502064de41928043047e1d740ce86a31142100413a80f88087029402b821911de23b42298043025904de57480a50186145c077850d00ae040c9bc8325227a227c089882b0f961f5c845823f0eba17f444586a303e504b611f888a818703bc05580c30f4e20ac298810326f21a3a081c0a52621030e86780a5015623ca052c0a5003e27ea052c057014a19b4133830d043202f428b833b257a4a543f487eb10fe3954835858f018613f486b92110bde158c353864c81872a4c0778b13014b099c05e80a5151e21dc54940a5817a099c95e81030fd221fc00f80ef00ae04b438680c3151e015c077834f0e9e099c28b830d252a4af43f4887f20d6163c3f787950fd61f5c3208453144e029412c86db122603ac5c5826f0ad61ddc305412d8156030c10b4103817a099c95e87f1104a2a2c318914a81bf0d9473040d38392043407489d281873cc406181150692143c293833101a61bc40a58f2d21aa3f0c36681f908d63d0c4898ec723de10ec315861920c61192069c3310692143c85390731ae6430431581030d8a09949768eca80df0c34572405793be015c05e874101a604b406f8137095a12dc4ca8a8b203e237c52f89a10256433c18b806f03b61e947d98a26826f037c069812d05c602f402b8517217e060c296412d817a145c02b80df025a044c2568995025f26840c688de825b20a4415887f0f4e433c1ad40df82a2034e05e805702fe062405e80ef0682145c02b80d3095212b425c84b7203e265452089a114be2c4c2ee830d257a42fc5499295025a1fa4423905f0c92191c43f85630d461a9c3b2879b0ffe1b2c126881d108a1cdc0d381b703861b7c87480df166e04bc5a240d3817a145c02b80d3217e04dc29640d381a6062602b80bd0a2e2a3c7fb8a40830720ac3d390cf11bd05fe1a0817f1482217446f417f89fe237a09bc8350f164af452040d3962603ba05eca95015702ac05e914d00ad02f600f80ab13fe04dc05e80ab01a605fc49c897281a7034c196852503be0d443a48f3f017208bc15d40bd815602f44f940d380ae02ae09b80ab2502034c58f91791e7e2a2c365818b046505fe9408a9281a702f452040ab817a149c0ac928102fd029604980ab014a117c069417f95222a4c8f28868826f4c4405ec0bd047605fa05ec189003e04dc05e81510306067c4b9916f1175067e00f89fe8307007c50041378a4a04dc20e80ee826f05fc05e815103061ba4545823b15d212b428a8136830705440c1819f1329072613182a8833f054457488de830702f40c181e282ff05fc0c4cf3301dd05fe05e805702a206240bf899515161ba40c1c1c9033e114c0c188e2833f23dc25c909110f6067c98241c9a19e1f6c3d7887d155a114c418887915cd05fe02b818909fa14940a881c9017a12b4574882704e220a441687dd0f4223bc8bc91030d960874290817f112622ac12281f482ff0d1c292815122f2440c3658ef105b205fc44b421d91620b64517418982a2015c05e818915161ba40f1c8f1219e1e9c4158a9d08a64dec550418982a2015c57488f082ff0c8c0bf41839ef642420bfc52503c502f60a880bd229a45e43748a8b0496015c574817f115902f6171914d00ae3cfc36580bd11c621a447240bda29a015c05c863f1e7e1b2c5748a8b132a3bcc548805710d228ac4d380bd13c9058686c8459087d0576192826b03da4b840ae8ce481bb22644c440bfa5ea0aea05ec33d04b20c5c09590bd0132076c3d287ab1f661f4c3e684df0e861d1479c821d03e202ec05e80bf030640dc0b0810501b905fe44484ad11860964085844b02fd02be057818884673b9c51542278c1e2112112cda71b3e0efc5f1422193e603cc46641eb9da23cfa0f3c9c913ae0cf450941e5896607aa0f0c4a90819072613580568347029c0f041a182ea0f7a0cdcfc50201063e04c840e831b39c454741898f6e23020afc5a91f4104be097815f24e105b619c833b116d05a67ec8e511655052e6b7909b05920b1c586819905ee1cf42ab86b723f5051642c85fa826f10bc16788e0826b23b46cb88f0822714c42968453068504465fb92ab1ad903e648490bb111903de6de847b1b950396872868c815f026c22440a38692065c070408783320382031c5330cc1016699b84d914e229bc535401f803e03ba022c3ad1c09) (ReplayFast.packedGroup 6 0x19ea060c06f0d0e012c07c82591ed102f607c862502ba1a3204fc04b098a03e41bb931924be3da2037cad50095010e0cc824c803f034c30986270c4a4434069801f02aa189c02182d7049a010c06983ff0c4e0b5c83b801f0c4a054c05b80ff0696147c284861f0c26458407c86890a7e13147968f85263200ec03782b30452053a037c2f90696194406082368087007c06986250c4e054c1ff834b02aa187c30991610bfa1bac39c87330952131426086a30d624324021824103264b441648257020a01bc44f88d3267e1e843f688cd02da454a037c06f013e03cc58a87a304e5027e4fc8311031a270404f896c80df27cc18b8a39031a28f2021d3190e661ce483b804280d702dc6218bbb19f233cc1df829a808701f405b80ff008620346218bbb00da0a6a021c0b700d60a0c5818b9f11022bd414d401f81a6189c31283ff0086054400f404381a6189c05e80d30c4e0ffc2fe8625014a01bc375817f026a0cec0214135813a04d49b687eb0f9641d42aa813704820502069c0d320aa092492a40d3a0e603e4069937902ba1a3422d815881a7034c0c88e9481a7034c10e82a50d6e155c8b080f904861a3483980b707fe0bdc17a82f9064a03fc0ac81bb05ae447c1268199046e194422e83771f0a00ec06041bb8aae45848b682c503260932069c0d30323142402540d3a0e6422c0ac80f91d2a0be42fd84ed06160bd417b908b03d21534121868d088a41cc1ff866d08ba0ddc069824105ae14f413486f1271e2a2c0d380b701fe0644062814f1e5205dc03281c5037627d425882810ced06ee14588d3053606ea0bbc0ff016e135402c89f50536310461a8863188d034e2a6837705f217ec27684f103d205dc29e824d016e098c09f8f850076034a131c24d05f20bd417b873904c608a40a382c284c708dc160814e8487087483980f90ba21a2c2e385df0aae090c126815910b214247b485fb0e5213b429f42438ba2171c10e855701f2422c9c0824306c60b5427387290e3a09a418185fa843b1ac44c284e50eb105762e385d101f225548fb86b105f217da07cc0f90095007e00f80ff016e057462a401f803e04d2108c5c1232d03e634285091aee03e433e87291ed103e607c86811ed106e650b810b1515048e4df88b912d627c404f89ee81f31314342827120aa41bc28486b70d62098c38f872d204a0ff434080ff1d2a0bdc17a812304222a2c15481b91e160b14142863501f23f5421e40f9968e03e410e847b021609f40798d0d076e340a154c1f91e6e39641bb81d7006618b421f421184c61a0415441238a121a04254905502463cdc7ae8e5906ee00cc21f85f51e222f5c0eb8926824714243408e95061642541fe902520aa048c299843d1e220844126935d1f6e075a091c9f511a603fc82a82a9034e2a2c14d80b70266313c6248c53188e313462287a908f620243d0806902450aa684a905504990a6e14d889a854b41cc9c08f6902b1098e35b8f0484bf01dc03e805507e106160d58f2f03de1ed4426861082770c4490890fd0d4617f4575902d01d604ec0c2405b80b64142113c55b0bde089c6934169811e0c220aec66702ba05a205fc0bf06110966394868c808b096412f804504c6302210ec21d076e0eac69c429d8a9e2dea02bc057129d057604e809902b90a6e0f686670132233a14cc299023e046c5ce4299987a04745cd42978d362772149c56d02cd037633380dd0132232a148ca0701e623b2145c28b1a0634341dd8d0a85170a2c68b83a31a110a2e1d7828a83eb328c64b83a5193503660fa80d90ce219cc71b428f823a0f1c08f8cde85170e946834285850a0a2c70e83a11be90a2e1d583a51bd90a167008de5076e382a141c1a71fd10a0633390e084ff177c03e418da276026c0c6427d888e27c213ac2d113b509c628d84c116d909be193905f0be61a8c3b1426d9a9a30a408c8d1c84cf13141fc41a984ce2ed466481a9197d099e1338bb103562eba133c1af0cfd09962fa843e84c7097c1d58c1a84c3361c6d192e517c1097e12c804507820ea46054045878a0f0c02242598c864c6c1e383b11bf9093e1ec903a848b0a7412e82e4847f0b946c582e6846b0f8c2f5423385ea47e20fcc1f9164629645a5421d9a8a34fc1d08d3a84332ef45df83b71785085e6dc8dc9082632320fccb2303f20ee41d08c0a83f32ffc1d68de283eb38fc71c86751c4507ce197861b20610406236810083c714242c0405f9dc2017c807918883c30b7439c41db898a115c5b641c982a6012a0decf3f0dc202e42d18edb226d06ee06b8e470265067e2269256833b0554025418d9c8e3ed20c5c54b2519018e7578062810f0d2437f8086803f007c4754189803e12d20c1c01f097905fe00f8a8082d3007c4ce415d803e236a0a5c01f08a9050600f8942826f007c4f04135803e27f2097c31b125104b68cb838f07e1044e02f805107e9040e02791ac8183030408640f991aa111c468407b867601ea077c1bb1e7d037e1a88f348187453493140bd803e26b2055c63903c202ac28083b91be102ae1e2933c814b007c525406f803e25d202bc9510d522432025c01f1519010e54c801f803e015c02182430205010e0258517008601bc0528a071ce225cc2568994814b01bc02b81030476012c28b804305f901be02180a51179012e02180ab1415)) (q (ReplayFast.packedGroup 6 0xc44187889e868723c40798a08868338ac1138e18867b0cf46f98e190516308a19ec33d1bde0a0c602433d83260af460c40c19d6e03041cc433980da049a19acdc71b66092c6de432586120c9413c827d1c550cc660c82591c050cb634b92ce864b303c7018e0d0a7a08dc70340bf866602fa191c4c522a90c861ec83d717ad0c7e12380b684cf1174025405781fe015a077c0ef04cd0c76545828118450c6e1a7851f23c50c5e6028249181d0c3661482ab18090c266118c2904e6303a182c305194632741248c98860b0c1464b824b19350c1613982ab19290c0e2fc865316c10bf602a8fb885f300b41bd854b20250bde01d8ac8817b04f405e42f180920a8c41c42eb800a0df212fc25f01550ba63af90db01550b8e262886e85b70c7c18e889e85b33e2416142d5853629320cfc311033d0b3e1ae877085970e7c2dd42c9873e0dba163c39f06d9060e1cf8182858b0e7c1c442c3873e0e1a160c39f0a810af61de8a5e85670efc52f42ab8776297a154c44714bd0a6e25d8a5e851f114452f428b8772297a142c3b714bd0a0e1e18a5e850312c452f427d8766297a13cc3b114bd09ce1d78a5e84e30eb452f42698756297a131c3a914bd09661d38a5e84970e9452f42498746297a121c3a114bd08de1e38a5e844f0f1452f42258782297a10ec5b714bd00061d58000837b0eac0de41e793a2079a10cc1911075081624b8fe283c7078c02541f98a92012a0fac19126ad07a6837804a834308140d041bd83560aaa0ddcb19234106e681d93730155064e1da8a5e831b2d8c74a41858dc61a820bfc5d709ed05f676e804482ef0fdc022845721b501b60368a5e82db16b40308e6e826b332c09a8bb318710576860839882b312cc0934155899a055408d811f179505566888cdd023a2efa055c0ab07f6297a0a5c41523d900060a581891032000489241539fe649b40a740578c7a203402b8cfe82a3147c0254143a2aa012a0a0c4bf009504de8cc8959016104d606580c9173d01c60388a5e808b0fe40228a5e822f085c6418411190d03ee27b808d029d03e61fa81f914bd016602c8a5e81a7120426b847e81834c2c04f40bda58203ea04fc0bd1c76027c72140bd817a1c3c38a8e32817b38f43888e2a813f1c4c718406b8982002c08b403b89ca4e2a00fc51b158d002e02581550016012c284857e8017072400f804b20de00ec82a800b12aa43843338f690c26187c05b806b05be177c1bb89f5013e1c9c7a98a8b1fda12c40fa409f803e012c83781c90016255401d90e113ea111c03690550cce02dc03582df0bbe1cc404f853d1745027e7c2806a8077007c025906f039203fc0058f690c3e255403582df0bbe00ec2628377013e14f40e78219017a34141e28d08817b0efc1dc8d12813f012c82a80b70536315201dc01f0096002c7b486130c3e2554837806b05be177c3988f5300760ddc99184e108ba023e13c91b68077007c025800b1ed2187c309906f00d60b7c2ef87311ea6072407f803b08ba3b7a01dcfed0516297a005c01f009641bc03582df036e19b400f804b00d61cb483781c901fe1c8435886b705be177c0d3905501f2002c86485570d1a07a422d845d1f0a070c05b8377013e00ec0a390cd017a3ddc02c89f4801719b400f804b01f201ac39085090e5a41bc0e480ff0d621adc16f85df034e41543a3870d0aa216bc28f91550a7e02dc22e8377001640e40478079000e102427b84950182034c091c66711ae036e04c899881a731146258c3d189a314c62083bb1f39030605b80c113964382060c11b0502316c62f87e518c1023e3a7866d0096142428f85510e8e40bc7259055016e16bc2c280ff034e027c0a38149092a090427b8409000e023c85083090eae02f44fa806d01822f641128bfd18362e9460f8c1d082e0612060c06d016e03045f28c27176a2e9c10d829681833fbc6008ba11806199c11340bd818202f406940c1816e0a6c6228c51189a310461a80c1189d02f606d83c7077a342204fc0ff013e02f4069828f01b72f0c1dd8bbc81a7345c5e083bf1a0d02f605b806d017a08946108ba5179a0a8c05740bd82362f3c5e487e517a5027e05b80ff13ea0a6c037c2991895002e1cb800b001a2c1a035c04b02a601bc025868b0a7a01bc0ce809f0cb619b400f804b20de03fc22d9055016e117428480f91e3e1cec39c86b706ee034c74a824105ee01f47cf803b0a6e01ac7a981e9219a050a035c07d01fe3fb47b680bd00d5034e344806e813f01bc345809f00de19b400f804b20de14f428f845d08b6415428480f90e723c7c39d86ed0d6e43242ab83771d2a0be412685fb034e13c424e80d303ae05f40029263073205da069c1a701fe02dc7d58543038a02f4145829b188a31446268c41186a3234060c56501b502f607f80b713ea0a0433b8c830776322a04fc06f003e012c284851f08ba027c2a186891d2a0bd431a814e813f01bc00f804b20de03fc29e8509037a116c82a80b708ba1a2c39c86791fda0ddc02c89f50536310a037c04b0a1235dc05e809f003e012c26280f900de177c34685fd04e2092c545824120aa41bc0a980ff01a618d406089f50246042c6998d2f076e34d2091c12301e62312060ccf319f2336c67b83b7037101be05e804b20aa41bc03784c500fa054c04f80c101a703fc03589f500da) (ReplayFast.packedGroup 6 0x9f4262848f04e230a213ece1f1c0609f460c448f84d213121a8c07d06a10cd62478334898737bc6f382691bed092e1258e02891f123c12182851b81123e6db82691b610d8e0c88d6082c71d245b084f721a2058c7f0835b86e2105200ec2eb003a0d6c6068c1504d230921adc35b044e09c4704435b9c3609f46ff42eb877200746168e0f04f238b200ec01d185a0d6c15e82ea86b70d6c71042eb877238b200ec4c3003a123c1758eab1bf2131c1b18d6b1abd0d8e7558dab06c64e7c7a38d4b1c8201243df87b3072a10442418119086a35ac68d8ca91b1e360400a85590a96059c1cc826b20190d8e7558dab07ce38a41418e1b083e0d8c72084c91eee2a2c23b8d4a8993165c20884f7092a352c15180490f86207408c881b1a3634a471a44c782ba37e2261ccc31bf1123e5c28b650ae64aba175c01d180230940aec57305d63ada00ec06d18022b8400e8c1d044a30542478c2b1a522f147ac83e7083e0d8c720815d082213dc24a811b17a1123e00e8c1d044a3054570848f1c820de61b185a9073200141bc436387ce107c1b1448f803a30741128c1515c216c466183e7083e3aac5f3815d08e210446b584f71abe12541cb8bd082bb2a2c7bb847717a1007666183951ad62f6c2b0848f17a212347208483081e10442388ae10b6210d45d48eab003a2f9c6af80490f7e1ecc0b3826b072e30ac7c0815c872f1c3c2614395872e0e542a582ea898b38341138c0e81c30b9c07082e4868f0b9c1a382e484c7098c70c8c2304e2381a131c263050609e47014263981e098c60c44c38d220bc2260cf7d02a90e962cd83b0861b0c341d28e2b056637ca25fcd3d0486351a136c065258a089c13644b58c6e18cc0ff8b8c890f12d424344bd86d2064c1efc07d03aa0f7a1d5ced906ee4e441bc854b224601120c9c193075512e60a883fa87470f9c21d84ed07f50da61b483a306d212e45fe8243181112ee4a486dd122912e61b482710516378225ac4b51b9e09246db44b58702092c25a4487890e37020a2c5570caa0512243cdb1055636fa220c5eb0882121c2e744ab8822139c1fd449b9a02046c69b41938326089424d41938956098c0c98de2895712ac6f5445588aa12c425bc2ab1c1912d66da82731b6112c612582491c5511566f38455095b09cc6fb44ab849237f224dc3ab04e60aac6ef41d782de0d540eb449787ce39ea240ca3b089a290a1efc481092e098c1ef44979b6609246de44878ae24e4c39a4417882e2a0a240cdbf1b8a090c6da43ab875637a46f082691be10eae1d58dfb049638521d5c243050a3812025c3ab00950ea61d4804a87170e2c025435d86ba012a23fce9700950b8e171804a86370c6c02542f785ee012a181c30300950c8e191804a81df03bc025447d9592012a192c325009511b67c3804a82db05b4025417782ee012a035c06b009511ae724804a88d33a6402544659fba012a22fd05900951176437804a807700ec025445b954e012a00fc01f0095076e0ed804a88b32db402540df81be012a22bc52b009511564ab804a88a73f4c0254451959a012a227cfa70095112e492804a889328d402542fb85f6012a223c865009510fe567804a88634e0c025442f8b86012a215d3950095108e8ab804a88434254025441da0aa012a20ccf25009510567a0804a88273a7402544118a36012a207c4c100951036262804a8803147402543ff88b6012a1fec45700950fee29f804a87f314ec02543f78a72012a1fac53700950fae285804a87cf141c02543df832636c21d3c3a700950f6e0258b610be217e21e3c5350095099602585a70a0e43b41328556878b012c283859b1f2e14cc33240638096141c2cd8062878733ec08b90e08783256c1df923f17a90efe08f811d19c10ef66848d3b023637c21ddc05520a10e7e1cf804a877314f4025405987ee01621dbce8d05910b662c582d8876b2b4450f8ade8767012c02284450649055e0ab804a876317ac1aa85e2875f1b9496343ada3b21e2206bc06d051e035a052c0a50a3e0414085814f069628421d5c46d15910ea619790591d2a11a434b86a0874f0c341d28957056638aa1d2c237057a37da186c30d18450e8e141826303262fe21d0c5eb06aa3a02198c21706610e7e29e80f887373df47e441f986a607e21c5d05500160d821c4c11918b90e1e6ea8dbb0496370a1b7cdf31ba6381c12581d51c550b6602682d8862f0c5c6f9836f184505fe07c81d7268635fa0b4c16902fd0e16126834f1d6a088c0a7437b8e92149427b435d8b3617ac2f38fad27260d721b6c28f05522a0a12ccdb31b7a074c12c4331866237ba1aac36d03a20d546e6425984b22fba1b6c36d03a2176c2b9837b1b760af45fb437b83a2176c588853d1ba50c5e18b8279057a379a1b7c2591c0d0db62ec885085e3165c178436b809a0e2a1b4c3691bd22fec13c8dde86d30da415e82591bf50da6603824918210d8e2498fec86bb2d9c06f8fbc86ab17541aa8a8e86b70a2c61643558bb60a3a122c24505cd0d461108bf71b9a09c41138dc31f4a37521a3d18b01c10c1e1a3830705160a145f943479b662fbc1598dc6860f2fac1138db684432fdc6dd828b1b990176397805c842f085c12182711809085e607828b1bcd05a60b484f68297088407f830719fd045e10b814b022d0b3e167876e861f)))) (q (q (q (ReplayFast.packedGroup 6 0x7e8db8861232d004e009826700ba00ec1a590d5003e114c17d82d7056e020200fc05d04ce004c0a88143007643542ee801f05a6120200fc0850bba0174009800b09e60b5c00f40858bba0174133801302a2050c01d90d50a960842040c5dd00ba099c0a8814f02be08c200fc26700ba00ec2ee800b02a20d2c86a83fb003e46dc1c185530dde126417d83590d8d007e20c825e8027177402e826700260204042823d003e02ac1e08267098a0fac274841101fe3c4c1d7813f033a0b741c2401f810a11ac009826700ba020411e84c507d602dc17b838f09f21774005801f033a09047df834f24d608bc34685fd0116317c651811b1899023e0c188230591007e133805d001617740098081010a11ac26284f907d6007c37682f7071e08f404740a59f6203fa047c065016e06741208781109e3efc1a7926b017608bc34685fd0116033c0528793011e1e9c72a8139111e0b6c3aa40a5987e31b408d8c56811f02dc0d5808b188231f408d8c588117037433381f70be62a1a042c08f0bba01741338013010a3e3c33c800b047a46ec32c80e4810b177402e826705f61ce4042857d014a46dc20c83fb09da4d8405282fb0afa01742ee8739028a1acc0ce808a828b43640a240a58bba002c1338659047a1a34872808f82a20c8a042c5dd0016017413380ab07e2465c02a83bb0d1a08f442090e5064613b420940818026177402e8267010a25640a8814301020bec9b0824104bd020633c80811f1d02162ee805d04ce021476e8383008a0904802408b84820b7a042c05d04ce00ec790838d05f61774893819d069e090416f8407050e00e613d8f9280271774005805d04ce021404582fb002615f40528045033a00e4040846b071a052404782df0d8e091c24590f10d19023e02e924903c209ec0dd824c8073099c02e801301160bec2be808f003e00e2047d263011d02064ac808e8073002c545805d0bba099c0458013014a011474f82fb0afa079c49b91b7006e00e4040855303521b1c0f084ba83cf0174133808b05f6004c2be808e814b0bec2be826700ba00b4047c4190971004e04582fb010a177402e870d04ce19b405583f100aa01fc0478585071a2a2c0ce81e71dbe21047ff8ffb1f7e093416f8ff3002602d40f6826b089605441fd84f905320ef410d80a518b50a662b683b719d1086e2b08f071d820b2a047c5dd04ce01741f880ab00aa022c17d8085073a067476f801f049a0b7c0a492490d7609ec0dd408b810a177402e826701161bb40ce808f01560fc40968edf10823b743c08ffb049a49ac96c8232811f022c37685dd04ce023c2a6857914d1023e045846b04ce35fc26285dd033a0fac042872100ba13841bf804524c624dc01b8edd24d6462c16f8247024601be14c806e8117177402e82670cf23e3c0a8814309c2023c1bf408580ba099c25c805d0bba1ce4229826707d60f9c34c8edd05d2021418f9226810b01742ee873904ce0f9c34c8edd07d616a40ce84530422138c274808524d60bfc17a82e900aa1e0478f808b16ee0932045c05d0bba1ce413383e70d323b741f5845309c613a404282e900aa1e041e78e9f034e091c0918c87024619b404586811872323c63d821b06da279a045c1170246322c63d8c67190616342334085833a017413385dd0d32114c39c8edd05d201543c083cf00161c343368ffb25920214062814d034e091c882808b017e09ac23b838919f20b0442287f90f6612b461f8eef19cd12b678192a488ef371c6c382c11e061584635438984c20b0442287f90712046c3fa8d2e871332247778db484c3373c08d8d3480df01bc1c48ba4814b042c0528fe7118906a60d48d5b04c211dc06580c91739120639c86ef042110362068e06887700b4829440f881a381c25b8de6881b12c42568df2875f11ac86d845281030ebc04080c9019a2eda1d7cbab18a6047c65242a986da0aa21cdce131c4e09c46194395833a29021b6c19d14820ca41aacb7f14ed0ca60e488de85230644262424f8392093c0ce848114ee2bb4470424f889a29da125c5890b7a3c3402441cd8772387a07bc151029d01761dc805d0e5e103420780f709be073470f8c1905660e546f741cd839a0e540e041cd85160a1461441c1980a089c6fb40f787720174397840d1f0a09f202ec3b900ba103c206824b26e61334198824b06da1334206840f00a218d403e8fb7069607041aa85cd08d20ebc78c405d881e103412593730e4613341278a8b00fa177c02e86d509b2135407b81c905210176125824f081a01f42e68355039a1ca41b683e7099a01748e5935107360ca48d38557080604f421d424f881e10341259373099a0cc2125c4cd081a0c1c207824f081a1334125436d881a0ee41b6840f099a4dcc127830689bf103c12744db9a8e0a146a644d99a6634c41218d2e86db103426683b9066213641dc840d00fa177c1b68dcc89b3103426683b90495135667b8cf3048633d2154c2a914fd133626a840d0772133426bcdcd1baa09a46e144d58d5a3e2c3af8147081a4ca401986ad077204d2267c46f08691336207840d072912fe25f8d4085230a3c14844c987ee13da1c9c403080a155c1c98010898f4a6c7468ce8898b10440a083fa89870284218448f84aa39cc129424b8496130c12182851c19092e6f7824b1c3d0b3e20082ce84fb) (ReplayFast.packedGroup 6 0x3d408d8087053e3aea09fc1a705ca3aac7a3834b01c104e60398eab034e01f45ee4129834e01f408b80730619046e1a480e081eb02ac00581a704a501ce08b81a726e6167c20880f50aea01cc00583b1001601d207ac5e901ea179a039c1171d6e001400693731a4a3aac1f381a72216119421e8073072615c40ce811b1efe0d1c1a84117834e04a49b98411022d04a66b581a700aa3aac5ee411b9fda3d1c20883fa822f3e9407a886680ab015480a40fd9f7202aa07dc29b067103d602e814281df0fcc1b440e5820211f206ec3e716320e742ab800d080648e2061c2a508fe0cb2054c41f20fa13da045c3a1074a462203dc59f076101ae0ce8a410392022c03d80091e7e3d1c365806b229a12a4386800b09963bcc248821311be40dc18880c31ffa01b46b2890304d2303a03dca9506da067403d8203083a072446f8a41134227ec19d825a80f707240ce808b01ba050400584a900d6290419d88df00da0c447568a93025229dc28287db0c9601ec1ab80eb1c9e27ec2fe80930d462684193933b087a35ac98980a881bb06745458a41039201ac97f80dd083a0c3a045c08b0012002c0a881c9033a050c22c8a4111be2a5453b8a93013601ea060ca411516037454a408b8016022c2088143075612f4005808b0822050c1d5845b00d60cf438680551f560302045c00b01164dcc07283df06d10396045815102863b62045c1510016050c05783ab2076064a035ca91065204c4035808b0026017400583ab02a2050a045c01300ba002c077406b802601740058411163e11ac1d582a901ca022c07a80af00fa404c7d5854b03c201aa07ac00b1d6e31bc69284c081cb004c02e800b01c903be0dc80e5832609fc1b440dda5fe18ec18988e481a7054422e40bf8f3202fc01680cf06fa257c7fe8e5909461ab481b8f310e7617b2067c281151502fe05f82ab0492033c08d826118de34c2067c0bf04920aac6e180551f9231bc67c40bf9a5e046c6798fc900aa410c24340b588c2002e133806d03920ffc133868b0d12067405a807d0a8e3e1412383b900164e4406782a508fe034c05f830481a7430480940cf8016099c1ff854701a63eac02a80c1019e0d8464440d381a60372005c26707fe002c39c873b1f56034c21d80dd84ce103205ac3b904ce1a2c1ff80b50619034e13383ff00fa4e4406785df08a9033e14d8ab3135e0b543f98a84817f099c03e83ff07160a6c1b740b599860c22057c3ab0155022e2a98efd030902169b9831680eb01740d3807d010a01d41ae8c75062e3f441b28e5b1d560abc0ef917680eb069c03e8075010b01740d383a700ba1cac2208d25062d01d602e830d1f0a31d2039c05d0861015e0c884210a520952004d1a90011007e4668a4f246e2632004d2ad003e00240a08401229a1d240e48f3f06a6015c0a783f72592498c07e907b01f60314027875e80af015c00f800904ce01cc20a814707ca04d2039c2671e7e0814004868d0ca601d4003807280eb10043a48409099101ce133801f00ae01cc1238147200a04d2039c147033a45341268057003e02140398074810b100479f820500120fdc1bd8267033a453412681a71e520414365868d028207ac0e48057003e2a2c25486570ca60214204800723323bdc15083031aae15640bf806507ca1e0405a8f03024e045c3cf8999103e034c045816704d60f0c87081ef1885022e3d887b9106e3af47c6929b1b3102160048057003e10541f280748103425c06480cb175901d6133813480af00240a08267033a1a34200914d0e92015c12681c926ba02dc79f81eb166601d481b80b1040a125a02bc1c904ce07f41058207083a00240a0868d0cae194c200874900263cfc1a98f79059e1a7c31e82bb0aae2ccc8b8876a803f00240a08267033a1a3432b8653229a10043a48013003e072479f81eb00ae091c0fe823e80af093405b81cf268603e434e8434803f00240ce914d0026007c1728423056e0d340a08401029e0fdc964907b02c5007e0e48267039e091c0ce868d0ca6015c00f841506e23f8446f89a11482289c52e8a9280af00240a082670d1a195c32982a51e7e07ac7af80f8803f099c12380090282067434686570ca610048a68749003e0d3421182d1055a0ccc7b2907b07ee05a200fc1cf02821004009826707ee3cfc0f591a501f23c246b4837e8013099c0ce8401229a004c1fd83eb1e7e0d4c0408ef30012007c1728edf039e3c4c0228edd0781007e133819d08020fec1a9868d229a02040048ef30076127479f86f30ca6198c1f58449087e004c00f824d0342022c042858301ea0dd402b919317ad022e747922702fa40da042c63d262e480c055802904bd007e133819d08020fec1a9868d229a02040048ef30076127479f86f30ca6198c1f58449087e18fc0098247016e007c98b861d1dba053c05d8c93016e045c4cc80dd043e0a5a00fc40107f60fac05b81a70d960d4c21f8749010a02fc0a5918f206e041476e801f0116231c0578c9081171f7c45e401f816e007c3ef8315192502160b7831903ad0206133840107f63cfc1f584490d1a195c00991b7232e07ac20c8045234a40048c882a11ffe01dc0d38247003f02dc0918c8519160b6463d401384ce01742ee80130802112458f845708a245e48db8211003e0bec34687691da203bc0a981cf08a5)) (q (ReplayFast.packedGroup 6 0x11cc6a4400f827a0352006cf8d0f8a0daa004c00d01a601c4006800f063a004c0d3800f003e2dd4006800900aa010c00680090026069c007801f16ea128c0ce835d00e615cc216842b0bce1684129825503be08cc96f40738026069c00f80750bd5015600981a7003e0d740ce800d001e002487b85a116ea128c0a38149091d010e02180ee803f0034007800900e20c22009c00d001e0024009801e80873c8499c8090803f002c1314013801a034a008c3fd00a90036007800900260e7c1dc819d004e0dc4009805d001e069c008800d02ea31cc6578c7103f6476c0d2826505ca1212006c02702a20dc40a081a70086007c1158e6b04ca0ad400684ce803f0044021801300ba003c0d3868d003e0b9408840438026003c5ee4011804e017400840278026003c004827c803f0674314804321b1004e0ce81a7004e004c00f84110016017400480731f464ce42ce868701220d44253811505c901ce01381a700260024007800b0661009e0d3805d0bd60674008401380160f8c0094011834e009c17282e704ba0ff400783e704a609541a48011200e01cc27a8469041e1192039c1a704a60d2412e900709de029c11a83fa80230d241fe822b045206640cb8b3b034602842ab835b06e202b4232801109ea1f42013d215001f069c007819d04a605440d3800f1ff6021c0a7830107ce009c954807d028211bc27b8403006206741a5805d05ca0f941f79195206e01cc335854b1c9a31c408b84ae804f069c0134087834e003c03e900506e6408c20a819d010e18a41264087834e003c0ce825280e706748ed824c808f12cc556401f80ba132a009c0130b92174c07e400f834e00c41f3807d098a007c0d3807d006205441a7800f033a0c6c0a780511fe640146348373087a11a427a804700e643640cc8e4c80e7069c12a81df041a0ae4726404787de0e8a007c151034e01f400781a7009e31a41148e4d003f069c00f802781a601f200fc36500ba069c17280270332007a013c05d05ce0b9412e834900fa05041f28031004e09548a690d90e02338c21e40279cce0284934401f834e01cc02e81a705ca15442a58fe1078e0b9c12e834900fa050454583e507de00c40328009004e0bb421e846909ea48748038681040616bc35f86cb056e011c0a7830b0176021c00f8ab711e614140c789b2803f456400f408780ba021c55985191499021e47f8ac5246e26ea039c05d05ca0f1c1a4922080ab0f9c262403187fa01f2007c3ef08b9002603980090796034a004c0730012003c018841309da13d402a845d0b5a069c02e8b39064101560398009082a003c01880a100aa021c19083650235021e20984ed08b901561fe83e7098a1262007c00900e60ff400783cd07ae0e8a007c00900e6021c1b88055071a16b4007405587ce155c2018160801f01cc009819d034e021c02a803117ae0b941b8800906e60ff41f3800f23d6400c06e85a906960434070400f80e6004c0ce81a7010e015401880a706e200241e584470d7e0dcc86c85a90722038c007846f01cd038e0d38bd7014e004407180e782a210ca071c2e501ce038c3288244810f01cc0048031082a4cb45ee841309da0f6422e4009834e0bf4039812901ea03a404383fd034e093400480ab06e210dc32a868c8013069c04380f5049a01cc0948009002603a401883fd0796050424c8bd7014e0b94173834904ba080c08986210caa1a3412e83e7085243642d488171e1e028a089c4990d7e4c2c14e839d02260b32094c08701ea046e0d3825481eb069c17e807301d200c407a814109322d2207ac03100e611740b686c081d3021c03983fd07ce31bc1e683d701ea03a207ec3e70aae13742f240f582ae131476940e980e60f342cf808707fa0f9c0d380e90aae14cc30a825481d30f5c1e683fd0ade10c2043c07307fa021c074859f07ae130a074c1a705fa021c018807307fa0f9c05581410932083c29980e90012476c2d2823d0cd503a60538bd700ba069c1b281fd041613ec12940a78b2a0ed2043c1a700aa00c403983cd07ce0ff405680a707960dc4213808709322f72043c41125320e3c58c86c88063069c01887fd006201cc1e583fd010e069c88840a382a213da018c1a700e604a407a83fd01460e440188c69015500c60d3854b072200c432783fd00ba03a486e92fd00d6078c0c540e9834e0854209840509e2067417382e502e230dc1589009002100c632783fd082a1194177803101fa10140bd817900ba004413b8ea901d20ac41a282e48147069c03983fd023604a407a81750aae15ec20a8cb7025a01740a0839d0272028c100823b09f5028e2bd841507fa044c0a0805d034e4bf49ae815705ca028c14e800904a904e603981a707fa04a407a811b0aae15ec20a812d02820e7409c81a726ba055c1264139834e0ff42bd8415025a01740b9819d05cd04b609680fc82370f9c08d412987fa0f9c2cf83cd0aea155c08dc4030a66085423440f580e603d41ec81410932121208bc209040e105207ac1a70ff60ff40d380ab06e20dcc6389107010f47ac22e407380e604e40438eab034e2f7c242408786ca04e40398117034e2f7c043812907720c1a043c1a702722f7c0398117010e01741864087834e04e45ef8073022e021c265830c810f069c17281150272069c17382e517be01cc08b8eab027e) (ReplayFast.packedGroup 6 0x147c5805d1166046468781d11f49001e14581c1000e1dec136400785160704002805d0002132c13e80210822123424184351ad638f42198cab1b263aac003801c800b0014007c263067a003c00980151c3e0a0c6144015846e089460c401384c60cf400783411845003e9b9841107f60f9c76c40079b5a159c0f780d0800b0014186800b004200041e08d29006e001c140829b023a2a2c6148309186210441bc90eb0aba30cc39884a105d60a942c48691155a2acc08085ff04d6461a003c06d184500160028381003e0c5a002c0010026001c00780051d71004e703937308e2002c03d870d184600043cc80710e4a1cac7198e310d223aac1788da8801f002c994831700f6021420883c10f321c9400784a0800f047460740018002351c005800707fa004c6a680151a823ae403d8c6f000a01745ea8d49057a4ca469e40158002351c00383fd002a2f5413c8074802b004c6a680011a8e001c0198030802700046a380750002351c00383fd055609cc11b8d3d1a82257c5ea40078002351c0098d4d004600546a4800717aa0f841ea8d3d1a82157c2c580171a5600940158d530e2a129404781ab08e634dc69687e71aa900ae0008d470046001c5ea83e11a7a005c6958025002635341ea8d410b16157c00a8d49005633843fa87f91a6e21140178ef9011e06ac23884731a5a3d2c6aa402f800e2f540098d4d002a35240008d4700460f8469e8d370fea1fdc77f83d51a82162c2598713058a355402687e71a5900ae00b8d2b004600046a3800717aa0f546a083e11a7a00546a480131a9a00a401785691a5a06ac01584b3151634dc14680e4805f001c5ea81cf1a6d00ae012858b0abe3be442287f90591005e0038bd5002e354c03f8d36802f001c5ea802b0026353401180011a8e0f546a0858b07c234f400a8d490e2a005c67087f51fde1fdc0d38eff00ee00f41614017800e2f540e28013002a00046a38023000e2f541ea92a903360a2469b4007802a01941e080131a9a00046a38065000e350400a80591a92002c86d8d53005e34ac00b81af107a1e6442288430f6620dc76b81ed0cd209540db8251088634b2017c015002635340008d4700ca001c2158058804700046a38075002635341558273046e34f46a082f917a9004e0008d470016004c1f68460802b00041dc8d46802700046a3800b166211841e983e90f320744334825504a6004c0ef87250c8a0c9c27d40139a823554251801315150006035824f000234f400a8023005e35041388bd50c0200ce0ea8d36805f008c00a800102ba34f2011c015000234f46a6822704d22f548208d40802b000469e801501a50006011800106ce111414584bf18de2f52011c02317aa000401783d71a820174019403f8d0608bc1e24033806635440208035081600041b3844500d6018c1e280df007e34ac94d87f71dfe0b0c0658599196608a4696403f806635443b480010aea071c3b64033806a102c0008591220203344028c630ff2200494d8d2a805f008c5ea8035002200041b3844501de202c0484023806a00041f780d2800300d422284db1a9a0d9c0008c63087a11a406680c909da10145ea8cb308ba44cc1ec804f018a34ac6a08229037a34b2000c44509b600446a6855f000219d43398d4f1aa2083c0178ce10046443c6968c791a82016c1dd8cb301962f52017c13d005e4d8c0584001888a136c6a68367006a102c008800117aa03e400c80cb1966016c6a8858710ea12640194001888a136c01a80d3006a102c6a6844509b60f640008d40806b01ac1274033835a34b200ac3e517aa0f2c6a0804107ba351c1f18d4d002a102c0668c632336353c33a8188802b0f945ea83dd1a8e032c6598bd5019a318c01981c91e39003e0e49346800f2f5404383d117aa352408f8ce117aa0ee46a48237006a35541e48d3d07fa003c631801516621e641fa83f9000e00fc0238d2d0b1a12946a986970086124c6ba84f6808701cc0468042808f00d46aa80610efd003e02380551a5a003c1e88eaa801f011c5ea8d49046e0ff40074047811204f42d880ab1a922f546a38227013a004421b8f7d01fe3a946a79051203a355433a868d0e26011c55d409d97aa3d6c048c0cb196502265ea8d47044e050404484991a5902266a38227079634f400c8141005e00fc2d88b310b1a0fdc1e3813d1efe03549a3840b09ee21d4828808901b101565ea8055010f08dc03ac3b91a9101565ea81ad0b1a0ff41e883c91a9234f400c84a51aa61e6414680bc806b0f541e883fd078200d40078c62807f06bc0d68d2b1a6e34b403081b4806b0f441ea83c907a635341e08bd500aa00fc0d781ad1a5634dc6968035036900fe1e88d4907a635341fa83d5079234f41e085890d962f5400c84a51aa600fc6968499032a12843cc8007051a040201fcbd50032157c2c48d490e26489442287f9058e210c41b87b3094a354c1e0803f030e027415087990cd2446414682df038634aa02ac1030087031c659400780860f4c6a683c91a7a0f545ea83fd1a920efc5988007000a00bc01a8c631a5601cc03a80551aa901d62498ea480e7002c77290a91aa2353c337841680ab06bc2af80190b121c4c91288450ff21ecc163809d1dad010e6a4804312be34f41558c6f1a99010e6a48bd5057a08dc69e8d4d003f06fc1e0401388f6))) (q (q (ReplayFast.packedGroup 6 0x19d43518327234624fc0d98060800700040178a41005a00ac1af87ed0f0a1e843f587a70fd21f74188802303da04c401886cb001e21b438c85b90b6a00141fe801912a200d400e81250266019c0348095007a361c0b287b10006041c0848a310dfa2a2a01ec16b01fe070c67b403592a21a8c18881ed026204ac07580f301e203b41a1827502d608e45188d871f9e27ac3dd81670d5e095c15387b10e860bcc0c081dd00050066000802f14820d7c3f6878500621b2c00787190b7200142da85b310da00ac3d087eb1caa1e9c1888505228239943aa85ff0d4a025404b80ed0032041409380670ef90016520835f0fd61e9c8fa8e5506222a1c2828e65000a1d52007c001005629041af87eb0f4e47d43f787c91caa0c44011813109662a2c37e8035150e003c28287db228239943aa9211066e27e404980eb000a047c38a81b304dd00d625480d3005900c679f802a800b03ac520802f06be1fac3d391f5004604c40028a87126609d4282914102d6003c049833704dd00b60008007005600bc14d8077004100ae0008a4106be1fb43d0802b009203ea015c0010262009400880c0804b29041af87eb0f4e47d453b4023952600bc8b789a08033001c0759037003202ec961878880430004147821d039a38aa00dc007007a015c018400d88da3062004c3b91941001e386800180020e52002d0e10c0e0d0a000c1c911be2a440e480050002001c89e800d00362a4c18892730fd61e9c72a8025144e24fc302804d0011006e002801b0b7e27ea00dd13d152500360e48005227a000418892730fd600344fd85bf15250036193841b1525001e5488355000300040109179000e00ac02983371d59000654a8b1f22f22a2c0038035001a40dc00080bb02162c04510400d800e0034032819f14ed00360e49179163e46644ac80b3028e3cfc05c800d07f23b94102837a800f45e458f805d089e008c036801a800b0154002800703d210e44fd400580ba026409189a9089e2c7c8bc806d000a006e31a801b1845001e02e806b005a26a44d3907f163e45e4003899680d701ac8b785050042393c8bc8337005501ae02e8aa310aa2c7c8bc8a7d000f01cc0118137000e01b431a8b9e80ab0cec02a89a11c9e14145494055867601540d88099134101560f4833b00aa25c4756809916e227dc3f780710f2a035a00cc3b907fa01dc00c402780d6009a00fc06b003d004e0358012801f01ac007405780d6015a03cc151075101de035808a80eb05441ed407382a20b8a038c15103b5018e0a8902e80c301ac8b2405f80d635ea02dc06b107d01660a88f0880ab01ac503405380d62a0a026d249151500660268018809f01ac128404d80be008a00cc0190765008e0a880228093041400240478e8e2c72022c1511f95009616e80248087096419a40418322063201ec06b045900ee0a08772806706445cc403180d61792017c06b151d00b603589a2805701ac514402983222c82013c57709690096282813a80471174002402180d62a7a00fc24f02a900761d681208017007422f832f214e10bc06980b70322078c38684b31516104426283d507da048c04f8c9300164bbc24f401d81a6117c19790a7016e329c22f832f214e048a005c03b0016117c19790a7016e10bc3a3870d0246324c009c1cf1669003e4628a31144641fc517400d801a020484b80cd177100360408c3a800f01740078007002601140c9802d00f20144006401b963e033a009c05d001e001c0098019881e2e040024013888a001c007805d0649001e0038f770009001e00981cf000d004e03e8007801e0174003801308220f9c1fd8021000a0e9c24a8d6680271184057400f8026074430b800f08c2002449f400f80ba3f0400740139f82001e02e800b001d00160028f85002600340038005003200a46328386803300341dc80178936374a009c00d0772001403e81d5017e374a006c00500fa00340ea80071b9a31bc6e182431b750036002807d001a073c6e6400d800e001403e800d050a073c6dd400d800a01f40e78dd4800f001403e81cf000a257c00386ad09ad001e0029391000a00b403c805300fa069c4af83b921ce10b40038471085600347168e071b52329c6c68f2f0f623bfc1b5400d800a3e1405f400787f20fd4002802d00f2014c01e807d034e3ff44af83b900022a2c003842d00420a0408581091c0e36a46538f8d08f6020c3df8e330ef202a400d8d18800f335c23a8cd0800b00141dc80050002001c2d8827d001a004c60c8285180a16c413e805d099635ac238848d18663aac1cc8bdd17d23e041cb8c308027000415982271bde3d1c7138013223a3892009c227056637bc6b58d87035e017426584711d560e5c6d2400d800e16c413e80050002152c00682b3044e37bc6c0826c801b16c413e85a90b5a16942a98021183230bc5f48c33050a19cc602800d18621574387824b004e3afc5ee400d8a96154c02e90c10d7e132c1bb819108fe109424440078002001c60c8c290026167c0068ed9042d004e002805d000e30a403583b0801b154c2d0859f0b3a00245f48c0f07360a8c23d800c800f00140038e1f00263e2c9624013800a0cc47a38e271d56369475b8def0032000403892c50092088480687bf039609ac3d982931b0d001e002800700260cc402e801580d601ea009c2710002) (ReplayFast.packedGroup 4 0xff41f48033016e008c653400d80162a2c520800106224bfc54a400b800200bc005829b0042003c000802f001601b414d828f0019003e003800f00164e4403e802f051e00547e080b50085002e0a080030016004401d801b03a607443cc4011800e0044005814100061d1c098801305220f540259105002d00460058141001e000c3a381910262004400f80ab006e4d1c25580a28023002c0a0800f000604c4008845f03c60a9419780ff1fae008c03740118022003c0a0800b00060f04098814d02821d1c0c88f5b02ee0e3403c804f0046088c0528c928023002c0a080030322011407b804f05ea01e422f838d02ee0f02005c003052200440058019009e001c00780230006007402d8c9302920454170832b043200e40f140238136036a00ec2bf000e000c08a847f05c1006600180290016050400780030e8e064430d81ff00c6000c197845f029204545c68e4b225609ec311400b800e00040088141001e000c3a3805107c21e040a48013022a043c0058c93013602644cc81f30052009c6dd8e4b1ada09ac2634011801e000c09880b7041e00a2007c011000b0004017828f053601b4006904300020a6c010802e80070004017800314820d7c3f787c90fd639543d3831100462a4c28287db228239943aa921113f6024c06680eb0bfa)) (q (ReplayFast.packedGroup 3 0x16000800b151600140038a4125fe0d7c3f587a722762a24000802f14820d7c3f587cb0f4e1fa440f800b1516001c97f80050966000c89e89b30132246423c812f1416134426980eb06560794519825d008e076495181f10bfa056c0fa82950d460b442318952800f0c4452040058002000c0058005001e001c54584b3005e00cc0fc8023026202dc65380ff00123154226833e800f001c0c883fd01723cfc2d181eb01f2030c21283710be20162007c001000e00140058a8b0966000c0c8800d06c6003c21f83e3006607e405c8f3f0b46004403a85f11f9a0b8402c8429007e04d2008c007054a1a5c020400f8262) (ReplayFast.packedGroup 1 0x33a072446f80010006002c545800500ca0094520835f0fda1e840ac8105001a02e489e805f206d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28150 : (runProg 6 (evenMask 217) (s28150,get4 s28150 0) p28150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h42 h64 h72 h76 h79 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4621 u39 39) u42 42) u103 103) u106 106)
  have u81 := (R (R (R (R Z4622 u39 39) u42 42) u103 103) u106 106)
  have u33 := (R (R (R (R Z4623 u39 39) u42 42) u103 103) u106 106)
  have u97 := (R (R (R (R Z4624 u39 39) u42 42) u103 103) u106 106)
  have u8 := (R (R (R (R (R Z4876 u39 39) u42 42) u72 72) u103 103) u106 106)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,(R (R Z5630 u39 39) u103 103),Z1127,Z1127⟩,⟨(R u45 Z1880 45),Z6843,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2742,Z7774,Z2742,Z2742⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1343,(R (R Z5797 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2214,(R (R Z6970 u64 64) u128 128),Z2214,Z2214⟩,(R u88 Z2870 88)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5192,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),Z6120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3046⟩,⟨⟨Z953,(R (R Z5447 u42 42) u106 106),Z953,Z953⟩,⟨Z1765,Z6648,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1175 88),(R (R Z5672 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1953,Z6867,Z1953,Z1953⟩,⟨Z2772,(R (R Z7811 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z272,Z5096,Z272,Z272⟩,⟨Z1360,(R (R Z5835 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2238,(R (R Z7015 u64 64) u128 128),Z2238,Z2238⟩,Z2942⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5372,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1527 93),(R Z6252 u28 28),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z7310,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3082⟩,⟨⟨(R Z985 u81 81),(R (R (R (R Z5481 u39 39) u42 42) u103 103) u106 106),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1819,Z6721,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z7605,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1234 88),(R (R (R (R Z5725 u39 39) u42 42) u103 103) u106 106),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1975,Z6904,Z1975,Z1975⟩,⟨Z2789,(R (R Z7848 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u79 Z340 79),Z5129,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,Z5870,Z1406,Z1406⟩,⟨Z2274,Z7091,Z2274,Z2274⟩,Z2994⟩,⟨⟨(R u80 Z710 80),(R (R Z5391 u39 39) u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1568 29),Z6416,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1025,Z5511,Z1025,Z1025⟩,⟨Z1835,Z6757,Z1835,Z1835⟩,⟨Z2652,(R Z7699 u28 28),Z2652,Z2652⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6930,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u65 Z440 65),(R (R Z5168 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u76 76),Z6012,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2312 45),(R (R Z7187 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3026⟩,⟨⟨Z901,(R (R Z5423 u39 39) u103 103),Z901,Z901⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6544,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3209⟩,⟨⟨(R u93 Z1076 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6810,Z1857,Z1857⟩,⟨Z2674,Z7734,Z2674,Z2674⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1134 88),(R (R Z5636 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6849,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2749,Z7782,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5080 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R (R Z5801 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2220,(R Z6985 u28 28),Z2220,Z2220⟩,(R u88 Z2882 88)⟩,⟨⟨(R u12 Z516 12),Z5321,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6168 u64 64) u128 128),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2358 109),Z7251,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3050⟩,⟨⟨(R Z962 u17 17),Z5455,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1789 u33 33),Z6676,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2577 49),Z7546,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1180 88),(R (R Z5683 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,(R (R Z6873 u64 64) u128 128),Z1960,Z1960⟩,⟨Z2776,Z7818,Z2776,Z2776⟩⟩,⟨⟨Z290,Z5101,Z290,Z290⟩,⟨(R Z1383 u28 28),(R (R Z5841 u42 42) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,Z7022,Z2242,Z2242⟩,Z2959⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5376,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1532 93),Z6276,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u64 64),Z7315,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3092⟩,⟨⟨Z992,(R (R Z5487 u39 39) u103 103),Z992,Z992⟩,⟨Z1823,Z6726,Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1242 88),(R (R Z5731 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2044,Z6909,Z2044,Z2044⟩,Z2805⟩,⟨⟨(R u8 Z357 8),Z5136,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,Z5956,Z1410,Z1410⟩,⟨(R (R Z2291 u76 76) u106 106),Z7101,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5396 u39 39) u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1590 93),Z6432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7382 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1029,Z5521,Z1029,Z1029⟩,⟨Z1845,Z6769,Z1845,Z1845⟩,⟨Z2660,(R Z7707 u28 28),Z2660,Z2660⟩,Z3512⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3860,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1304 u81 81),(R (R Z5768 u42 42) u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6949,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R Z2838 u103 103)⟩,⟨⟨(R Z455 u77 77),(R (R Z5172 u42 42) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z7206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3031⟩,⟨⟨(R Z908 u17 17),Z5430,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6560,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2530 49),(R Z7516 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3255⟩,⟨⟨(R u93 Z1088 93),(R (R Z5569 u42 42) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1861,(R (R Z6817 u64 64) u128 128),Z1861,Z1861⟩,⟨Z2678,Z7741,Z2678,Z2678⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3675,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1138,(R (R Z5656 u42 42) u106 106),Z1138,Z1138⟩,⟨Z1936,Z6856,Z1936,Z1936⟩,⟨Z2757,(R (R Z7793 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z244 u77 77),Z5087,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1351,(R (R (R (R Z5820 u39 39) u42 42) u103 103) u106 106),Z1351,Z1351⟩,⟨Z2225,(R Z6989 u28 28),Z2225,Z2225⟩,(R u49 Z2895 49)⟩,⟨⟨(R u79 Z555 79),Z5352,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1503 29),Z6196,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z7265,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3055⟩,⟨⟨Z970,Z5462,Z970,Z970⟩,⟨Z1801,Z6696,Z1801,Z1801⟩,⟨(R u49 Z2587 49),Z7554,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R (R Z5691 u42 42) u106 106),Z1186,Z1186⟩,⟨Z1966,(R (R Z6882 u64 64) u128 128),Z1966,Z1966⟩,⟨Z2780,(R (R Z7831 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R Z294 u72 72),Z5111,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1392,(R (R Z5849 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u12 Z2251 12),Z7054,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2973⟩,⟨⟨Z671,(R (R Z5382 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7344 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5492 u42 42) u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1827,Z6735,Z1827,Z1827⟩,⟨Z2628,(R Z7688 u28 28),Z2628,Z2628⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5740,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u8 Z2049 8),Z6913,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2812 u39 39)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5149 u39 39) u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1441,Z5976,Z1441,Z1441⟩,⟨(R u45 Z2297 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3003⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z5401 u42 42) u106 106),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1594 93),(R Z6500 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u88 Z1033 88),Z5531,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1849,Z6774,Z1849,Z1849⟩,⟨Z2665,(R Z7714 u28 28),Z2665,Z2665⟩,Z3534⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3868,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1329 u28 28),Z5775,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2189,Z6954,Z2189,Z2189⟩,Z2843⟩,⟨⟨(R u12 Z470 12),(R (R Z5176 u42 42) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1477 29),(R Z6060 u28 28),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z7214 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩,⟨⟨Z926,(R (R Z5435 u39 39) u103 103),Z926,Z926⟩,⟨Z1750,Z6596,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z7524,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1116 u24 24),Z5589,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1865,(R Z6832 u28 28),Z1865,Z1865⟩,⟨(R u113 Z2708 113),Z7748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5666,Z1148,Z1148⟩,⟨Z1947,(R (R Z6862 u64 64) u128 128),Z1947,Z1947⟩,⟨Z2768,(R (R Z7802 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z261 8),Z5091,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1356,(R (R Z5831 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2232,Z6995,Z2232,Z2232⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z567 12),Z5357,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),Z6220,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z980,(R (R Z5474 u42 42) u106 106),Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6712 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),(R Z7578 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1228 88),(R (R Z5710 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1971,(R Z6890 u28 28),Z1971,Z1971⟩,⟨Z2784,(R (R Z7839 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z299 u72 72),Z5115,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1400,Z5856,Z1400,Z1400⟩,⟨(R u12 Z2261 12),Z7085,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z2985⟩,⟨⟨(R Z695 u16 16),Z5387,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2474 80),Z7353,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u88 Z1021 88),Z5505,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1831,(R (R Z6747 u64 64) u128 128),Z1831,Z1831⟩,⟨Z2646,(R Z7692 u28 28),Z2646,Z2646⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z5754 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6919,Z2068,Z2068⟩,Z2820⟩,⟨⟨(R u1 Z408 1),Z5159,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1450,Z5996,Z1450,Z1450⟩,⟨(R u45 Z2303 45),Z7174,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3011⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5411,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6520 u28 28),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2522,Z7492,Z2522,Z2522⟩,(R Z3205 u128 128)⟩,⟨⟨Z1042,(R (R Z5543 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1853,Z6799,Z1853,Z1853⟩,⟨Z2669,(R (R (R Z7729 u28 28) u64 64) u128 128),Z2669,Z2669⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1336,(R (R Z5792 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2205,(R (R Z6958 u64 64) u128 128),Z2205,Z2205⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z502,Z5188,Z502,Z502⟩,⟨(R u93 Z1486 93),Z6084,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z7242 u28 28),Z2329,Z2329⟩,Z3042⟩,⟨⟨(R Z932 u81 81),Z5442,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6632,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2554 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3319⟩,⟨⟨(R Z1121 u24 24),(R (R Z5618 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1869,Z6839,Z1869,Z1869⟩,⟨(R u113 Z2726 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3642,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1128,(R (R Z5631 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z6844,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R (R Z7775 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R (R Z5798 u42 42) u106 106),Z1344,Z1344⟩,⟨Z2217,(R Z6982 u28 28),Z2217,Z2217⟩,(R u88 Z2873 88)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5317,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),Z6132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z7248,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3047⟩,⟨⟨Z954,Z5450,Z954,Z954⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6652 u64 64) u128 128),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2574,Z7537,Z2574,Z2574⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1177 88),(R (R Z5673 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1954,(R (R Z6868 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2773,(R (R Z7814 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z281,Z5098,Z281,Z281⟩,⟨Z1380,(R (R Z5837 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2239,Z7016,Z2239,Z2239⟩,Z2946⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5373,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1528 93),Z6256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7311,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3086⟩,⟨⟨(R Z986 u81 81),(R (R Z5484 u39 39) u103 103),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1820,Z6723,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z7606,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1236 88),(R (R Z5728 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1976,(R Z6906 u28 28),Z1976,Z1976⟩,⟨Z2792,(R (R Z7852 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5130 u39 39) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,Z5871,Z1407,Z1407⟩,⟨Z2276,Z7092,Z2276,Z2276⟩,(R Z2995 u106 106)⟩,⟨⟨(R u80 Z712 80),(R (R Z5392 u39 39) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1580 93),Z6424,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z7370,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u88 Z1026 88),(R (R Z5513 u39 39) u103 103),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1836,Z6758,Z1836,Z1836⟩,⟨Z2653,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2653,Z2653⟩,Z3503⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u93 Z1292 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6931 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2835⟩,⟨⟨(R u65 Z441 65),(R (R Z5169 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1463 u76 76),Z6016,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2313 109),Z7202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3028⟩,⟨⟨(R Z904 u17 17),(R (R Z5424 u42 42) u106 106),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6548,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2527 49),(R Z7512 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3228⟩,⟨⟨(R u93 Z1077 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6811,Z1858,Z1858⟩,⟨Z2675,Z7735,Z2675,Z2675⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1135 88),(R (R Z5637 u42 42) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨Z2750,Z7785,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5081 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,(R (R (R (R Z5817 u39 39) u42 42) u103 103) u106 106),Z1348,Z1348⟩,⟨Z2222,(R Z6986 u28 28),Z2222,Z2222⟩,(R u88 Z2885 88)⟩,⟨⟨(R u12 Z522 12),Z5325,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,Z6172,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z7258,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3051⟩,⟨⟨Z967,(R (R Z5456 u39 39) u103 103),Z967,Z967⟩,⟨(R (R Z1791 u33 33) u39 39),Z6680,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),Z7547,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1181 88),(R (R Z5685 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1962,Z6875,Z1962,Z1962⟩,⟨Z2777,(R (R Z7822 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z291,Z5103,Z291,Z291⟩,⟨Z1388,(R (R Z5842 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2248,(R (R Z7026 u64 64) u128 128),Z2248,Z2248⟩,(R Z2967 u42 42)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5379,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z6280,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2457 u16 16),(R (R Z7319 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3093⟩,⟨⟨Z993,(R (R Z5488 u42 42) u106 106),Z993,Z993⟩,⟨Z1824,Z6729,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z7618,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1245 88),(R (R Z5733 u42 42) u106 106),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u8 Z2045 8),Z6910,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2809⟩,⟨⟨(R u8 Z360 8),Z5139,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7120 u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z2999⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5397 u42 42) u106 106),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6440,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),Z7383,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1030,(R (R Z5524 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1846,Z6771,Z1846,Z1846⟩,⟨Z2662,(R Z7710 u28 28),Z2662,Z2662⟩,Z3528⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3861,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1307,(R (R Z5770 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6950,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2839 u103 103)⟩,⟨⟨Z459,(R (R Z5173 u42 42) u106 106),Z459,Z459⟩,⟨(R u29 Z1469 29),Z6032,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z7208,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3032⟩,⟨⟨Z920,Z5431,Z920,Z920⟩,⟨(R (R Z1734 u33 33) u42 42),Z6564,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u49 Z2531 49),(R Z7517 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1091 u81 81),(R (R Z5570 u42 42) u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1862,(R Z6829 u28 28),Z1862,Z1862⟩,⟨Z2679,Z7742,Z2679,Z2679⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨Z1139,Z5662,Z1139,Z1139⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,⟨Z2762,(R (R Z7796 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z247,Z5088,Z247,Z247⟩,⟨Z1353,(R (R (R (R Z5821 u39 39) u42 42) u103 103) u106 106),Z1353,Z1353⟩,⟨Z2229,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2229,Z2229⟩,(R u49 Z2902 49)⟩,⟨⟨(R u79 Z556 79),Z5353,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1504 29),Z6200,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z7266,Z2382,Z2382⟩,Z3060⟩,⟨⟨Z971,Z5464,Z971,Z971⟩,⟨Z1811,(R (R Z6700 u64 64) u128 128),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,(R (R Z5692 u42 42) u106 106),Z1190,Z1190⟩,⟨Z1967,(R (R Z6883 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2781,(R (R Z7832 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z295 u72 72),Z5112,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R (R Z5850 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u12 Z2252 12),(R (R Z7067 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z2976⟩,⟨⟨(R Z692 u16 16),(R (R Z5383 u42 42) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1552,Z6364,Z1552,Z1552⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7345 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5493 u42 42) u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1828,(R Z6737 u28 28),Z1828,Z1828⟩,⟨Z2633,(R Z7689 u28 28),Z2633,Z2633⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5748,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u8 Z2050 8),Z6915,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2815⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5150 u42 42) u106 106),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1443,Z5980,Z1443,Z1443⟩,⟨(R u45 Z2298 45),Z7150,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3005⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R Z5402 u42 42) u106 106),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6508 u28 28),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2512 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u88 Z1034 88),Z5532,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1850,Z6777,Z1850,Z1850⟩,⟨Z2666,(R (R (R Z7717 u28 28) u64 64) u128 128),Z2666,Z2666⟩,Z3536⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨(R Z1330 u28 28),Z5785,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,Z6955,Z2197,Z2197⟩,Z2846⟩,⟨⟨(R u12 Z471 12),(R (R Z5177 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1483 29),Z6064,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R Z7238 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037⟩,⟨⟨Z927,(R (R Z5436 u42 42) u106 106),Z927,Z927⟩,⟨Z1751,(R (R Z6600 u64 64) u128 128),Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z7525,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3263⟩,⟨⟨(R Z1117 u24 24),(R (R Z5601 u42 42) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1866,(R Z6833 u28 28),Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5668,Z1167,Z1167⟩,⟨Z1948,Z6863,Z1948,Z1948⟩,⟨Z2769,Z7803,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z262 8),Z5092,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1357,(R (R Z5832 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2235,Z7002,Z2235,Z2235⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z569 12),Z5360,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1508 29),Z6224,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z7278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z981,Z5475,Z981,Z981⟩,⟨(R Z1815 u97 97),Z6714,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2602 113),(R Z7580 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3401⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,⟨(R u88 Z1229 88),(R (R Z5717 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1972,(R (R Z6900 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2785,(R (R Z7841 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z300,(R (R Z5119 u39 39) u103 103),Z300,Z300⟩,⟨Z1402,Z5857,Z1402,Z1402⟩,⟨(R u12 Z2262 12),Z7086,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z2987⟩,⟨⟨Z696,Z5388,Z696,Z696⟩,⟨(R u29 Z1557 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),Z7356,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u88 Z1022 88),Z5507,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1832,(R Z6753 u28 28),Z1832,Z1832⟩,⟨Z2649,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2649,Z2649⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),Z5757,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2070,Z6922,Z2070,Z2070⟩,Z2822⟩,⟨⟨(R u1 Z421 1),Z5160,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,Z6000,Z1452,Z1452⟩,⟨(R u45 Z2304 45),(R Z7177 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3012⟩,⟨⟨Z883,Z5414,Z883,Z883⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6524 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z7494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6801,Z1854,Z1854⟩,⟨Z2670,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2670,Z2670⟩,Z3569⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3878,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1337,(R (R Z5793 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2209,(R Z6960 u28 28),Z2209,Z2209⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z506 u76 76),Z5189,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),Z6092,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z7243 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3043⟩,⟨⟨(R Z933 u81 81),Z5444,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1761 u97 97),Z6636,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2555 113),Z7532,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3320⟩,⟨⟨(R u88 Z1122 88),(R (R (R (R Z5625 u39 39) u42 42) u103 103) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1870,Z6840,Z1870,Z1870⟩,⟨Z2731,Z7769,Z2731,Z2731⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1132 88),(R (R Z5632 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1906 109),(R (R Z6847 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2746,Z7776,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z221 65),Z5073,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z5799 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2218,(R Z6983 u28 28),Z2218,Z2218⟩,(R u88 Z2876 88)⟩,⟨⟨Z512,(R (R Z5319 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1495 93),Z6152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z7249,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3048⟩,⟨⟨(R Z959 u17 17),Z5451,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6656,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2575,(R (R Z7538 u64 64) u128 128),Z2575,Z2575⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1178 88),Z5679,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,⟨Z2774,(R (R Z7816 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z282,Z5099,Z282,Z282⟩,⟨(R Z1381 u28 28),(R (R Z5838 u42 42) u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2240,Z7020,Z2240,Z2240⟩,Z2947⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5374 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1530 93),Z6268,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7313,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3087⟩,⟨⟨(R Z988 u81 81),(R (R Z5485 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1821,Z6724,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1238 88),(R (R Z5729 u39 39) u103 103),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2030,Z6907,Z2030,Z2030⟩,Z2796⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5131 u42 42) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5872,Z1408,Z1408⟩,⟨Z2285,Z7093,Z2285,Z2285⟩,(R Z2996 u106 106)⟩,⟨⟨(R Z722 u77 77),(R (R Z5393 u39 39) u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6425,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2495 49),Z7371,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u88 Z1027 88),(R (R Z5514 u42 42) u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1837,Z6759,Z1837,Z1837⟩,⟨Z2654,(R Z7705 u28 28),Z2654,Z2654⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨(R u93 Z1293 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6946,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z446 65),(R (R Z5170 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1464 u76 76),Z6020,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2314 109),(R Z7204 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3029⟩,⟨⟨(R Z906 u17 17),Z5427,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6552,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2528 49),(R Z7513 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6812,Z1859,Z1859⟩,⟨Z2676,Z7739,Z2676,Z2676⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1136 88),Z5647,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨Z2754,(R (R Z7786 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z5082,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R (R (R (R Z5818 u39 39) u42 42) u103 103) u106 106),Z1349,Z1349⟩,⟨Z2223,(R Z6987 u28 28),Z2223,Z2223⟩,(R Z2887 u128 128)⟩,⟨⟨(R u79 Z550 79),(R (R Z5345 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1501 29),Z6180,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z7259,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3052⟩,⟨⟨Z968,(R (R Z5457 u42 42) u106 106),Z968,Z968⟩,⟨Z1799,(R (R Z6688 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1183 88),(R (R Z5686 u39 39) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1963,(R (R Z6877 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2778,(R (R Z7826 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z292,(R (R Z5107 u39 39) u103 103),Z292,Z292⟩,⟨Z1390,(R (R Z5847 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u12 Z2249 12),(R (R Z7030 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5380,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),Z6284,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7331 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3094⟩,⟨⟨Z999,(R (R Z5489 u42 42) u106 106),Z999,Z999⟩,⟨Z1825,(R (R Z6730 u64 64) u128 128),Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5735 u42 42) u106 106),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u8 Z2046 8),Z6911,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u8 Z366 8),(R (R Z5141 u42 42) u106 106),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,Z5964,Z1412,Z1412⟩,⟨(R Z2293 u76 76),(R Z7121 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3000⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z5398 u42 42) u106 106),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1592 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1031,(R (R Z5525 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1847,Z6772,Z1847,Z1847⟩,⟨Z2663,(R (R (R Z7711 u28 28) u64 64) u128 128),Z2663,Z2663⟩,Z3531⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3864,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1327,(R (R Z5771 u42 42) u106 106),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z6952,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2840⟩,⟨⟨(R u12 Z460 12),(R (R Z5174 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1470 29),Z6048,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z7209,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3033⟩,⟨⟨Z923,Z5433,Z923,Z923⟩,⟨(R Z1735 u33 33),(R (R Z6568 u64 64) u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1095,Z5586,Z1095,Z1095⟩,⟨Z1863,(R Z6830 u28 28),Z1863,Z1863⟩,⟨Z2680,Z7746,Z2680,Z2680⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3679,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z5664 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1940,Z6858,Z1940,Z1940⟩,⟨Z2763,Z7797,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z249 8),Z5089,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1354,(R (R (R (R Z5822 u39 39) u42 42) u103 103) u106 106),Z1354,Z1354⟩,⟨Z2230,Z6992,Z2230,Z2230⟩,(R u49 Z2908 49)⟩,⟨⟨(R u79 Z557 79),(R (R Z5355 u39 39) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),Z6208,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3066⟩,⟨⟨Z972,(R (R Z5466 u42 42) u106 106),Z972,Z972⟩,⟨(R (R Z1812 u97 97) u103 103),Z6704,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5695,Z1193,Z1193⟩,⟨Z1968,Z6884,Z1968,Z1968⟩,⟨Z2782,Z7834,Z2782,Z2782⟩⟩,⟨⟨(R Z296 u72 72),Z5113,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1395,(R (R Z5851 u42 42) u106 106),Z1395,Z1395⟩,⟨Z2259,Z7082,Z2259,Z2259⟩,Z2979⟩,⟨⟨(R Z693 u16 16),Z5384,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨(R u80 Z2468 80),(R Z7347 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1017,Z5503,Z1017,Z1017⟩,⟨Z1829,Z6742,Z1829,Z1829⟩,⟨Z2639,(R Z7690 u28 28),Z2639,Z2639⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5749,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R Z2051 u39 39),(R (R Z6916 u64 64) u128 128),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2817⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5157 u39 39) u103 103),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1446,(R Z5988 u28 28),Z1446,Z1446⟩,⟨(R u45 Z2299 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3006⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5405,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1606,(R Z6512 u28 28),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1035,(R (R Z5534 u39 39) u103 103),Z1035,Z1035⟩,⟨Z1851,(R (R Z6778 u64 64) u128 128),Z1851,Z1851⟩,⟨Z2667,(R (R (R Z7722 u28 28) u64 64) u128 128),Z2667,Z2667⟩,Z3540⟩⟩,⟨⟨⟨Z183,Z3875,Z183,Z183⟩,⟨(R Z1333 u28 28),Z5788,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2198,Z6956,Z2198,Z2198⟩,Z2852⟩,⟨⟨(R Z484 u42 42),Z5182,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1484 93),Z6068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z7239 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3038⟩,⟨⟨(R Z930 u81 81),Z5438,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1754,Z6608,Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z7526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3317⟩,⟨⟨(R Z1118 u24 24),(R (R Z5610 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1867,(R Z6835 u28 28),Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7757,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),Z5670,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,Z6864,Z1950,Z1950⟩,⟨Z2770,Z7806,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5094 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1358,(R (R Z5833 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2236,Z7003,Z2236,Z2236⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z574 12),(R (R Z5365 u39 39) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1509 29),(R (R Z6232 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3080⟩,⟨⟨(R Z983 u81 81),Z5476,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6715,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨(R u88 Z1231 88),(R (R Z5718 u42 42) u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1973,Z6901,Z1973,Z1973⟩,⟨Z2786,(R (R Z7842 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z5120 u42 42) u106 106),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1403,Z5861,Z1403,Z1403⟩,⟨(R Z2263 u42 42),Z7088,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z2990⟩,⟨⟨(R u80 Z708 80),Z5389,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R Z6408 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2479 80),(R (R Z7361 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3105⟩,⟨⟨Z1023,Z5508,Z1023,Z1023⟩,⟨Z1833,Z6754,Z1833,Z1833⟩,⟨Z2650,(R Z7697 u28 28),Z2650,Z2650⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z5759,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6925,Z2073,Z2073⟩,Z2828⟩,⟨⟨Z429,Z5162,Z429,Z429⟩,⟨Z1454,Z6004,Z1454,Z1454⟩,⟨(R u45 Z2305 45),Z7180,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3018⟩,⟨⟨Z894,Z5415,Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z6532 u28 28) u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z7495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u29 Z1056 29),(R (R Z5552 u42 42) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1855,(R (R Z6805 u64 64) u128 128),Z1855,Z1855⟩,⟨Z2671,(R (R (R Z7732 u28 28) u64 64) u128 128),Z2671,Z2671⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3879,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5794 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2212,Z6964,Z2212,Z2212⟩,Z2867⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5190,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z7244 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3044⟩,⟨⟨(R Z934 u81 81),Z5445,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6640,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2556 113),Z7533,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩,⟨⟨(R u88 Z1124 88),(R (R Z5627 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1871,Z6841,Z1871,Z1871⟩,⟨Z2734,Z7770,Z2734,Z2734⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1133 88),(R (R Z5634 u42 42) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1917 109),Z6848,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,(R (R Z7781 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z5074,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1346,(R (R Z5800 u42 42) u106 106),Z1346,Z1346⟩,⟨Z2219,(R Z6984 u28 28),Z2219,Z2219⟩,(R u88 Z2879 88)⟩,⟨⟨(R u12 Z515 12),(R (R Z5320 u42 42) u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1497 93),Z6160,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z7250,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3049⟩,⟨⟨(R Z960 u17 17),Z5452,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6672 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1179 88),(R (R (R (R Z5680 u39 39) u42 42) u103 103) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,Z6870,Z1957,Z1957⟩,⟨Z2775,(R (R Z7817 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z283,Z5100,Z283,Z283⟩,⟨(R Z1382 u28 28),(R (R Z5840 u42 42) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2241,(R (R Z7021 u64 64) u128 128),Z2241,Z2241⟩,Z2953⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5375 u42 42) u106 106),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),Z6272,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z7314,Z2435,Z2435⟩,Z3088⟩,⟨⟨Z989,(R (R Z5486 u39 39) u103 103),Z989,Z989⟩,⟨Z1822,Z6725,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z7612,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1240 88),(R (R Z5730 u39 39) u103 103),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u8 Z2043 8),Z6908,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2802⟩,⟨⟨(R u8 Z354 8),Z5135,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R (R Z5950 u64 64) u128 128),Z1409,Z1409⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7094 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5395 u39 39) u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1583 93),Z6428,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 Z1028 88),Z5518,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1838,(R (R Z6763 u64 64) u128 128),Z1838,Z1838⟩,⟨Z2659,(R Z7706 u28 28),Z2659,Z2659⟩,Z3506⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3857,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1299 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),(R Z6948 u28 28),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z5171 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1465 u76 76),Z6024,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2315 109),Z7205,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3030⟩,⟨⟨(R Z907 u17 17),Z5429,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7515 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6813,Z1860,Z1860⟩,⟨Z2677,(R (R Z7740 u64 64) u128 128),Z2677,Z2677⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1137 88),(R (R Z5655 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1935,(R (R Z6855 u64 64) u128 128),Z1935,Z1935⟩,⟨Z2755,(R (R Z7790 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z5086,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R (R (R (R Z5819 u39 39) u42 42) u103 103) u106 106),Z1350,Z1350⟩,⟨Z2224,(R Z6988 u28 28),Z2224,Z2224⟩,Z2893⟩,⟨⟨(R u79 Z551 79),Z5351,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1502 29),Z6184,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3054⟩,⟨⟨Z969,Z5460,Z969,Z969⟩,⟨Z1800,Z6692,Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z7552,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1184 88),(R (R Z5689 u42 42) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1965,(R (R Z6880 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2779,(R (R Z7829 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z293,(R (R Z5108 u42 42) u106 106),Z293,Z293⟩,⟨Z1391,(R (R Z5848 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2250,Z7039,Z2250,Z2250⟩,(R Z2971 u42 42)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5381,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),Z6288,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7343 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3098⟩,⟨⟨Z1005,(R (R Z5491 u42 42) u106 106),Z1005,Z1005⟩,⟨Z1826,Z6734,Z1826,Z1826⟩,⟨Z2626,(R (R Z7629 u64 64) u128 128),Z2626,Z2626⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5736 u42 42) u106 106),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u8 Z2048 8),Z6912,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z2811 u39 39)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5148,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1440,Z5968,Z1440,Z1440⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R (R Z7127 u28 28) u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3002⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5400 u42 42) u106 106),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6496 u28 28),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2508 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3158⟩,⟨⟨(R u88 Z1032 88),Z5530,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1848,Z6773,Z1848,Z1848⟩,⟨Z2664,(R Z7712 u28 28),Z2664,Z2664⟩,Z3533⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3866,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1328 u28 28),(R (R Z5772 u42 42) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6953,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2841⟩,⟨⟨Z465,(R (R Z5175 u42 42) u106 106),Z465,Z465⟩,⟨(R u29 Z1474 29),Z6052,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z7210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3034⟩,⟨⟨Z924,Z5434,Z924,Z924⟩,⟨(R (R Z1736 u33 33) u42 42),Z6592,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2549 113),Z7522,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1114,Z5587,Z1114,Z1114⟩,⟨Z1864,(R Z6831 u28 28),Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,(R (R Z5665 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1943,Z6861,Z1943,Z1943⟩,⟨Z2764,Z7801,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z258 8),Z5090,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1355,(R (R Z5827 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2231,Z6994,Z2231,Z2231⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z562 u76 76),(R (R Z5356 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z7272,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z979,(R (R Z5473 u39 39) u103 103),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6708 u64 64) u128 128),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z5709 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,⟨Z2783,(R (R Z7836 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z297 u72 72),Z5114,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1396,(R (R Z5852 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u12 Z2260 12),(R Z7084 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z2983⟩,⟨⟨(R Z694 u16 16),Z5386,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z6377,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3102⟩,⟨⟨(R u88 Z1020 88),Z5504,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1830,Z6746,Z1830,Z1830⟩,⟨Z2645,(R Z7691 u28 28),Z2645,Z2645⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5753 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2067,Z6918,Z2067,Z2067⟩,Z2818⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5158 u42 42) u106 106),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1448,Z5992,Z1448,Z1448⟩,⟨(R u45 Z2302 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3009⟩,⟨⟨(R u80 Z819 80),Z5407,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z6516 u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7490 u28 28),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3202⟩,⟨⟨Z1039,Z5541,Z1039,Z1039⟩,⟨Z1852,(R Z6795 u28 28),Z1852,Z1852⟩,⟨Z2668,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2668,Z2668⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3876,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1335,(R (R (R (R Z5789 u39 39) u42 42) u103 103) u106 106),Z1335,Z1335⟩,⟨Z2199,Z6957,Z2199,Z2199⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z491,Z5187,Z491,Z491⟩,⟨(R u93 Z1485 93),Z6080,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7240 u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3041⟩,⟨⟨(R Z931 u81 81),Z5439,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z6628 u64 64) u128 128),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2553 113),Z7527,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3318⟩,⟨⟨(R Z1119 u24 24),(R (R Z5617 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R (R (R Z6838 u28 28) u64 64) u128 128),Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z5671,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z6865,Z1951,Z1951⟩,⟨Z2771,(R (R Z7807 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z267,(R (R Z5095 u42 42) u106 106),Z267,Z267⟩,⟨Z1359,(R (R Z5834 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2237,Z7014,Z2237,Z2237⟩,(R u113 Z2934 113)⟩,⟨⟨(R u12 Z580 12),(R (R Z5366 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),Z6244,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7307,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3081⟩,⟨⟨(R Z984 u81 81),Z5478,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,(R Z6720 u28 28),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z7590,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1232 88),Z5721,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1974,Z6903,Z1974,Z1974⟩,⟨Z2787,(R (R Z7845 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z306 8),Z5126,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1405,Z5869,Z1405,Z1405⟩,⟨Z2273,Z7089,Z2273,Z2273⟩,(R Z2993 u106 106)⟩,⟨⟨(R u80 Z709 80),(R (R (R (R Z5390 u39 39) u42 42) u103 103) u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),Z6412,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u128 128),Z7364,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1024,Z5509,Z1024,Z1024⟩,⟨Z1834,Z6756,Z1834,Z1834⟩,⟨Z2651,(R Z7698 u28 28),Z2651,Z2651⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5761 u39 39) u42 42) u103 103) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6926,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2831⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5165 u39 39) u42 42) u103 103) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u76 76),Z6008,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2307 45),Z7182,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3023⟩,⟨⟨Z900,Z5416,Z900,Z900⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6536,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z7496,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z5559 u39 39) u42 42) u103 103) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z6807 u28 28),Z1856,Z1856⟩,⟨Z2672,Z7733,Z2672,Z2672⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3880,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1342,(R (R Z5795 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2213,Z6966,Z2213,Z2213⟩,Z2869⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5191,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),Z6116,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z7245 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3045⟩,⟨⟨Z941,(R (R Z5446 u39 39) u103 103),Z941,Z941⟩,⟨(R (R Z1763 u97 97) u106 106),Z6644,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2557 113),Z7534,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩,⟨⟨(R u88 Z1125 88),(R (R Z5628 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1879 45),Z6842,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2736,Z7771,Z2736,Z2736⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28150 ok28150)
