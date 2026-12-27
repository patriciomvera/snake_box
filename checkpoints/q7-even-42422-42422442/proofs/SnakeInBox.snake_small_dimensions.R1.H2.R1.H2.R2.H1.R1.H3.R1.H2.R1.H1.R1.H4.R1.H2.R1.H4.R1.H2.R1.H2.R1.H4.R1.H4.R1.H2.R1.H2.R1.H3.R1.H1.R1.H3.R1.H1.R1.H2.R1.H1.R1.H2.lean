import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32781 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408153) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 1117010366271782998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 6493992579054663139336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 107763951239216) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895236) (lf 3293515) (lf 13422895236) (lf 13422895236)) (node (lf 11216124826914795126824) (lf 100067638165556) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1053954476615417994) (lf 6789194529629104635916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 127557308317776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 6124994653782087483412) (lf 14295916691) (lf 14295916691)) (lf 7852679219)) (node (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466222563498) (lf 7896107282434980642868) (lf 104466222563498) (lf 104466222563498)) (node (lf 6241755165) (lf 127553416003606) (lf 6241755165) (lf 6241755165)) (lf 135805189939383))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 98530627489893313900199942) (lf 7674638242969750470664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 8781713125362212110384) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049483) (lf 3539285) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 117659958689846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323595) (lf 6789068429939049660430) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735787) (lf 1949806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 12214255651) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1135006070465789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 8707691946493453205524) (lf 121510330671253) (lf 121510330671253)) (lf 112434528969722038816768052)) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 8707691955289546227748) (lf 8523604047) (lf 8523604047)) (lf 136905775456441))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 639016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621449416) (lf 114361557975096) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5301723143) (lf 3260771) (lf 5301723143) (lf 5301723143)) (node (lf 93091568025196665124454420) (lf 116561655005256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523139599) (lf 7674593210272011567118) (lf 44535523139599) (lf 44535523139599)) (lf 62129856946225)) (node (node (lf 153935386148872) (lf 14227767363) (lf 153935386148872) (lf 153935386148872)) (node (lf 35737953542185) (lf 1080973869248479272) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248573974) (lf 127553281785876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 134705544077493)) (node (node (lf 57728185999399) (lf 918839882200670272) (lf 57728185999399) (lf 57728185999399)) (node (lf 1040447) (lf 1144030862041055310) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 6789194543922755797030) (lf 1925351) (lf 1925351)) (lf 139104597409980))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 131952938975276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 5534662810227242549260) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429613) (lf 127556503011396) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161436819) (lf 3342711) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 16643981390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843434569) (lf 8781532962685419290638) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107185)) (node (node (lf 157236471513110) (lf 819740898585133084) (lf 157236471513110) (lf 157236471513110)) (node (lf 136351858475188) (lf 7379562416274619760686) (lf 136351858475188) (lf 136351858475188)) (node (lf 778323) (lf 101165136543766) (lf 778323) (lf 778323)) (lf 113038991888536552793096246)) (node (node (lf 90068884478223274941366282) (lf 1117004865827602499) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12953575601) (lf 78074452492296) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 8781587019075087368230) (lf 6778560549) (lf 6778560549)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1117024659922944112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377215173) (lf 8707601867903835865096) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 114361021104176) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 12080234548) (lf 132504104607919) (lf 132504104607919)) (node (lf 42336231399437) (lf 8707691942095406694412) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 1704016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248530) (lf 3473791) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 7379562406379015110684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 82473304375316) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 125906229436549) (lf 1116987276527599660) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575901) (lf 7379562420672666271798) (lf 4362575901) (lf 4362575901)) (node (lf 2072797) (lf 8560036937906308562980) (lf 2072797) (lf 2072797)) (lf 9150697582724241866934))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 117658213859356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127007083520135) (lf 8781442887394336833544) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803303) (lf 8560172056890246201400) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112710479093893) (lf 3473751) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 6789077437138304417806) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 8781713156148537688168) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117657878806662) (lf 12886237248) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653868811560468630) (lf 963870381587218472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 107762072190996) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664576213)) (node (node (lf 819750800901554310) (lf 1116991674574110772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16980091053) (lf 1144019866924728384) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 108862657576996) (lf 2089183) (lf 2089183)) (lf 136905708437688))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510375) (lf 16643981352) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 8560226073697495678984) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8707908139066776682552) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597698182) (lf 3342697) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025331) (lf 138551887888456) (lf 134702591025331) (lf 134702591025331)) (node (lf 43435743043599) (lf 91268994875406) (lf 43435743043599) (lf 43435743043599)) (lf 62129722695761)) (node (node (lf 1279072875734867988) (lf 16107462768) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 66524279119913) (lf 1117010363385823272) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164759) (lf 9076536757075279380502) (lf 135804116164759) (lf 135804116164759)) (lf 9150688575524852891828)) (node (node (lf 57727649128485) (lf 1116998268757762112) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 1144052852273938510) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8560081975002093977638) (lf 1990891) (lf 1990891)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 936859236700815496) (lf 6051198665889813790732) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 127556503011396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 131955623329876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513271052884082760) (lf 114358739402766) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507057856721)) (node (node (lf 1573020) (lf 954852741669879836) (lf 1573020) (lf 1573020)) (node (lf 499763) (lf 8855337970971087274030) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 9076626829067826954262) (lf 1827037) (lf 1827037)) (lf 140204444672231)) (node (node (lf 11745452171) (lf 116553870327875) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 78074452492296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445)) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1144052854756982908) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 6789149491433807593480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 114361021104176) (lf 16577847527) (lf 16577847527))) (node (node (lf 909820592747806859) (lf 3457359) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131953275027628) (lf 136351522422836) (lf 131953275027628) (lf 131953275027628)) (node (lf 59928551661581) (lf 108861046964236) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 900814488306286632) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200348022960848916) (lf 6789149498030877360148) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2007157)) (node (node (lf 1026919682161262724) (lf 819750800632234030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8389107765) (lf 9298059833138968330294) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 8560081973902582349860) (lf 14832803997) (lf 14832803997)) (lf 66528440393833))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 139648446742556) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035937878814244998) (lf 7674674271766769500168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 8560181064089500958776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095354028164) (lf 3391835) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 116561118134336) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 82472901722126) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017710) (lf 130857722298476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 13422362691) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 900825483422728232) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 114359142055956) (lf 1761367) (lf 1761367)) (lf 139104933028053)) (node (node (lf 26940786663461) (lf 864791188510081078) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592303) (lf 963880277192065096) (lf 4362592303) (lf 4362592303)) (node (lf 14899970256) (lf 129753378816036) (lf 14899970256) (lf 14899970256)) (lf 2072701))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 98967589650476) (lf 97318524477583) (lf 97318524477583)) (node (lf 12101532530700077006856) (lf 127552476479496) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15772246187) (lf 129754720993336) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 7231952417295469838350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312605488510992464)) (node (node (lf 12684861589) (lf 16912769148) (lf 12684861589) (lf 12684861589)) (node (lf 8120705081) (lf 7379562415175108132908) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 9076545764274534137878) (lf 999917328870719638) (lf 999917328870719638)) (lf 69827109511271)) (node (node (lf 31339370061833) (lf 1080973869248479299) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738222010417) (lf 76974940848136) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 7674674288259443916838) (lf 1876069) (lf 1876069)) (lf 14093884494345342271550))) (node (node (node (lf 4899020805) (lf 3195205) (lf 4899020805) (lf 4899020805)) (node (lf 35737416622121) (lf 112161863598126) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044949476249731208) (lf 6124994649384040972300) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091621) (lf 129755660517446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704687637) (lf 3219847) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258007) (lf 131955757547606) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 114358739402766) (lf 16174948553) (lf 16174948553)) (lf 1085498367919587536)) (node (node (lf 417827) (lf 1116978477548462108) (lf 417827) (lf 417827)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 108861718052886) (lf 1827019) (lf 1827019)) (lf 136905775440055)) (node (node (lf 26941055131685) (lf 136347495546947) (lf 26941055131685) (lf 26941055131685)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 135251071254566) (lf 16443547845) (lf 16443547845)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 95667980976156) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834058006599) (lf 8781397851398063046664) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1441840) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888517) (lf 3375445) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 135249326424076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 1900648) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 712727) (lf 11678277678) (lf 712727) (lf 712727)) (node (lf 135802505322663) (lf 864790088797028392) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 7231952420594004721684) (lf 134704470319301) (lf 134704470319301)) (lf 66528305913909)) (node (node (lf 25841275035655) (lf 1116988373153112110) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953559221) (lf 7527172407557188288576) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7231952429390097743908) (lf 1826911) (lf 1826911)) (lf 1693419988264484920))) (node (node (node (lf 10000375941) (lf 3408175) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 12214255656) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453701) (lf 9076626821371245559816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 114361557975096) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828892453707908) (lf 3539291) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 8560027918612425900046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144045712696983726)) (node (node (lf 1261038683465875464) (lf 13690830915) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 66524816023607) (lf 1144019866924613672) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672326) (lf 129752305074196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 136905641074869)) (node (node (lf 31339370061863) (lf 1116992774085738550) (lf 31339370061863) (lf 31339370061863)) (node (lf 516151) (lf 8855401035659521736776) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 1711436585126035516))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 112161729380396) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 8781695088973470040072) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 108864805060676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 8560117990604973473806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312605488242360368)) (node (node (lf 4228046863) (lf 89620666974236) (lf 4228046863) (lf 4228046863)) (node (lf 136902151184567) (lf 7896107278036934131756) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 9076590800270807924758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975260759)) (node (node (lf 1400875) (lf 112155421147203) (lf 1400875) (lf 1400875)) (node (lf 1441187619047702576) (lf 6493893499862860808200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 101166210285606) (lf 7852630117) (lf 7852630117)) (lf 140204243140798))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 99740291179273090748661770) (lf 6789140486433576091660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091565) (lf 1622086) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 136355548954736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718232147) (lf 8781695092272004923406) (lf 7718232147) (lf 7718232147)) (lf 1085498367650955440)) (node (node (lf 1466531) (lf 100066497314856) (lf 1466531) (lf 1466531)) (node (lf 1548459) (lf 8855301945472603127860) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 129752439291926) (lf 6241820749) (lf 6241820749)) (lf 135805995245751)) (node (node (lf 59926672416805) (lf 963886874261880899) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 82472499068936) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 8560118009296671146032) (lf 7047274567) (lf 7047274567)) (lf 3162383))))) (node (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 1117010363385823299) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747322053) (lf 6789140484234552836104) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 108863462883376) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 11216124835161333678120) (lf 105565196386356) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1679437) (lf 96766418878476) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 129756331606096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 139654889193596) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 6493929535256949604372) (lf 16309215443) (lf 16309215443)) (lf 16577896691)) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 9298059832039456702516) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 6494001601647080685604) (lf 8389369885) (lf 8389369885)) (lf 9372063017957968363734))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 112160655638556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217785703672605851654) (lf 96766150443016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 130853695766576) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093899) (lf 3359063) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 81373390077966) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 135256305746036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 864791188308672552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 101165002326036) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028083)) (node (node (lf 88859811120685952352403462) (lf 918833285130903604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 9298059838636526469184) (lf 12685058205) (lf 12685058205)) (node (lf 778319) (lf 8781478931584518651940) (lf 778319) (lf 778319)) (lf 136905641238713))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 14227767336) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 127555697705016) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 117661166649416) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806791) (lf 91268994875406) (lf 61028331806791) (lf 61028331806791)) (lf 62129856913489)) (node (node (lf 1286173) (lf 14362001443) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 1135017065582231592) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 134150351650836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9298276040563618513108)) (node (node (lf 57727112241161) (lf 105558351306816) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 1117024657037197390) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 7305703377987562766374) (lf 1990887) (lf 1990887)) (lf 139104597278908))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 136350985551916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 6789041407241773760524) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 129755526299716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 945853788350218387) (lf 3375481) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 16912449614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 108861181181966) (lf 62127843418185) (lf 62127843418185)) (lf 132507192074449)) (node (node (lf 157236471513102) (lf 900805692213452828) (lf 157236471513102) (lf 157236471513102)) (node (lf 136352328261814) (lf 9150449847353957941294) (lf 136352328261814) (lf 136352328261814)) (node (lf 778315) (lf 8560117995003019984918) (lf 778315) (lf 778315)) (lf 140204444672243)) (node (node (lf 11745468587) (lf 1135019264605519939) (lf 11745468587) (lf 11745468587)) (node (lf 12953559225) (lf 8559928836122088685576) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 114360350015526) (lf 15906709733) (lf 15906709733)) (lf 3227907)))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1135039058432458864) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 8781388844198808289288) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 8560226095687728234544) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3539277) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928820162629) (lf 101164465455116) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 8707908152260916215888) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087049461892) (lf 3506559) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505339063) (lf 7822320292945868685340) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158341) (lf 8559964871516177481748) (lf 64327135158341) (lf 64327135158341)) (lf 16577880243)) (node (node (lf 810742502000967812) (lf 1135001675037114412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389140541) (lf 7527136373262611120182) (lf 8389140541) (lf 8389140541)) (node (lf 1810589) (lf 91270471270436) (lf 1810589) (lf 1810589)) (lf 9372063017957162926262))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 131951865233436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023044231) (lf 96766150443016) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 107764488110136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 3490135) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 109964048269376) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 7305586271203111387150) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 129757942218856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117659959222418) (lf 12885450816) (lf 117659959222418) (lf 117659959222418)) (node (lf 1515577) (lf 1080963973643681832) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 8560172037099036901396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664576181)) (node (node (lf 1035927981531652258) (lf 1135006073083625524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980091037) (lf 9150666030031676768320) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 8781541981979301953572) (lf 17114587351) (lf 17114587351)) (lf 1121531563521933496))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510351) (lf 16912449576) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874249) (lf 8707800026287440527368) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8781695115361749106744) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3285391) (lf 95667109314694) (lf 95667109314694)) (node (lf 99517816152213) (lf 139651399532616) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197556239) (lf 96766553096206) (lf 61028197556239) (lf 61028197556239)) (lf 62129722695729)) (node (node (lf 1279072875734867980) (lf 16107044931) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8120639541) (lf 1144031961552699432) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 6494001593950499291158) (lf 135804653068487) (lf 135804653068487)) (lf 9298262528114529304756)) (node (node (lf 31338833158153) (lf 1144019866924638272) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 8781442903887011250214) (lf 1925283) (lf 1925283)) (lf 1720444884563640382))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 100067235512366) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560226109437932765320) (lf 7305577262904345001996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 129755526299716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329093) (lf 3473785) (lf 1946329093) (lf 1946329093)) (node (lf 65424767508519) (lf 136353669906516) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 8560226076996030562318) (lf 14027432137) (lf 14027432137)) (lf 132507057856689)) (node (node (lf 303139) (lf 954848888547205148) (lf 303139) (lf 303139)) (node (lf 499755) (lf 1116988373153202222) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 101165136543766) (lf 1810643) (lf 1810643)) (lf 140204444672215)) (node (node (lf 15772016811) (lf 117658683621454) (lf 15772016811) (lf 15772016811)) (node (lf 565315) (lf 7231790284410349322248) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1359910) (lf 16443613413) (lf 16443613413)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 1144052852273938499) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 7674593206973476683784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 127555160834096) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 138550545711156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114947140) (lf 114358605185036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574827) (lf 129756331606096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 188435) (lf 1335336) (lf 188435) (lf 188435)) (node (lf 100617327796375) (lf 918828887084204072) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879316) (lf 6789194534027151147028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727329415221)) (node (node (lf 8412526040113556504708) (lf 864786790463569966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 9371846809433940754486) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 8707655926492527198244) (lf 16980353229) (lf 16980353229)) (lf 66528440393785))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 11543085096) (lf 26941189349391) (lf 26941189349391)) (node (lf 8486466154191170060422) (lf 8560117987306438590472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 8707755016679445807160) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 3440987) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 117660629778496) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886822541) (lf 6125057700878335901710) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 135255768875116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3825393685) (lf 13423370312) (lf 3825393685) (lf 3825393685)) (node (lf 66524279136309) (lf 918839882200645672) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 8560226080294565445652) (lf 65426781003847) (lf 65426781003847)) (lf 139104933028021)) (node (node (lf 31338833174565) (lf 918834384642531382) (lf 31338833174565) (lf 31338833174565)) (node (lf 532543) (lf 1144024264971239496) (lf 532543) (lf 532543)) (node (lf 827459) (lf 135250937036836) (lf 827459) (lf 827459)) (lf 1711436585663037532))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 100067101294636) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614661) (lf 129751499767816) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 9076870042139403075640) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422740499) (lf 3441009) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 131955086458956) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364581849158054887438) (lf 7305739393590442262542) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13577312605488510992432)) (node (node (lf 12684861581) (lf 16912449603) (lf 12684861581) (lf 12684861581)) (node (lf 8120639529) (lf 7527172396562072010796) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951382) (lf 91269531746326) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69827109511255)) (node (node (lf 57728186064937) (lf 1135017065582231619) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568176) (lf 5534662808028219293704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 8560118003799113007142) (lf 7852597349) (lf 7852597349)) (lf 140204310388927))) (node (node (node (lf 4899282953) (lf 3227973) (lf 4899282953) (lf 4899282953)) (node (lf 62125695688745) (lf 11677581358) (lf 62125695688745) (lf 62125695688745)) (node (lf 1663051) (lf 6493929530858903093260) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 130855172161606) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004465157) (lf 3375485) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 131955422757064) (lf 129751902421006) (lf 131955422757064) (lf 131955422757064)) (lf 1085498367919587504)) (node (node (lf 1351843) (lf 1134992876326379548) (lf 1351843) (lf 1351843)) (node (lf 1414164371881738282) (lf 7379517383576880857140) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 114359276273686) (lf 1728715) (lf 1728715)) (lf 136905775308983)) (node (node (lf 59926672416811) (lf 138549404860494) (lf 59926672416811) (lf 59926672416811)) (node (lf 1614019) (lf 8559955857719852957704) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7305739412282139934768) (lf 16443547813) (lf 16443547813)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 56630687899719) (lf 91268592222216) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 8707908134668730171440) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932933) (lf 3391829) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 1146892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856700463) (lf 130857722298476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838921751) (lf 11677491246) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322647) (lf 900818886352863272) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 7305739396888977145876) (lf 117112149942421) (lf 117112149942421)) (lf 68727329300533)) (node (node (lf 56628003282983) (lf 1135002774548742190) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953559213) (lf 900825483825446976) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 7305739405685070168100) (lf 6376054863) (lf 6376054863)) (lf 1693419988130267192))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 12885426216) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 101164197019656) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 8560226100085774745656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 139650862661696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 8781388847497343172622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385)) (node (node (lf 153933104447496) (lf 1335374) (lf 153933104447496) (lf 153933104447496)) (node (lf 3825655849) (lf 918844280247222312) (lf 3825655849) (lf 3825655849)) (node (lf 12617996332616565440534) (lf 130851816718356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664461525)) (node (node (lf 26940786663433) (lf 1135007172595253302) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 9298122893429356281928) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 14020088509751603462204))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 11543363628) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 108864805060676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3309941) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 14227767374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 8781478919489890746382) (lf 1712209) (lf 1712209)) (lf 13577312604388730732592)) (node (node (lf 6375530511) (lf 774708756574732316) (lf 6375530511) (lf 6375530511)) (node (lf 136902151184565) (lf 9298059827641410191404) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 96767089967126) (lf 778333) (lf 778333)) (lf 69826975162455)) (node (node (lf 3154485291) (lf 954875276826345539) (lf 3154485291) (lf 3154485291)) (node (lf 1441187619047669808) (lf 6789041405042750504968) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 108862791794726) (lf 7315693637) (lf 7315693637)) (lf 140203706269886))) (node (node (node (lf 109960357789828) (lf 3342663) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446957) (lf 136351119769646) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772262603) (lf 90169349013516) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 127556637229126) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 138554572243056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151123) (lf 129751902421006) (lf 5839151123) (lf 5839151123)) (lf 1085497268139327664)) (node (node (lf 1351717) (lf 112155286855720) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 9150449850652492824628) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 134150485868566) (lf 8389369941) (lf 8389369941)) (lf 140204310323415)) (node (node (lf 59926672416781) (lf 1117009266760155220) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 9076473698983914684424) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8707691961886615994416) (lf 7047274535) (lf 7047274535)) (lf 3244303))))) (node (node (node (node (node (lf 548875) (lf 3490073) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 1135024764781297750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840344261) (lf 90169080578056) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 8560181059691454447664) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885804043) (lf 3391821) (lf 2885804043) (lf 2885804043)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921925) (lf 96766418878476) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167116) (lf 130855843250256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810733704834072708) (lf 3408255) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 900805692213231644) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 7305586274501646270484) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 99517413499013) (lf 810742495423397932) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 9371846808334429126708) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 6789149506826970382372) (lf 1810645) (lf 1810645)) (lf 9372063017957968363702))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 10469621788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 8560081958509419560968) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 135251742343216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835723) (lf 3408215) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 136351656640566) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 8781316789903305113614) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 1998964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 12214362166) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 900819985864507432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 7305793440084505690132) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641320661)) (node (node (lf 100617059360903) (lf 954862087988478004) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091061) (lf 9371846814931498893376) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 101166076067876) (lf 1040479) (lf 1040479)) (lf 136905708437736))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 14362001448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 108860778528776) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 135252279214136) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961593105863866925062) (lf 3342691) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 131954818023496) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 8560036925811680657422) (lf 44535523106831) (lf 44535523106831)) (lf 62129856913457)) (node (node (lf 1279055281468375052) (lf 14362632278) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 66524816023605) (lf 1144024264971190312) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164807) (lf 6789140491931134230550) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618513076)) (node (node (lf 31339370061861) (lf 963875879145463872) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 1135039055815114830) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 7674638259462424887334) (lf 1892547) (lf 1892547)) (lf 139104060407996))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 138550008840236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 78074720927756) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 135253084520516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 17046683726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010252525640) (lf 8781541969884674048014) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 132507192074417)) (node (node (lf 1288081174635397134) (lf 918820090991370268) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 136352328261812) (lf 9371810776238875213870) (lf 136352328261812) (lf 136352328261812)) (node (lf 680011) (lf 8707691947592964833302) (lf 680011) (lf 680011)) (lf 136905775538391)) (node (node (lf 11611234443) (lf 1144026466477916236) (lf 11611234443) (lf 11611234443)) (node (lf 12953559217) (lf 8707502788712033533960) (lf 12953559217) (lf 12953559217)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1135043456478969976) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 90169080578056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8707800048277673082928) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 105564995961004) (lf 117659824472116) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388872717) (lf 107761535320076) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 8781695128555888640080) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957683957892) (lf 3539327) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1144000075715428380) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 90169885884436) (lf 64327135043605) (lf 64327135043605)) (lf 16309182643)) (node (node (lf 1026919682631049378) (lf 1135001672419401772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4094074925) (lf 9150449851752004452406) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 6789194542823244169252) (lf 14832804045) (lf 14832804045)) (lf 9372058511608756486326))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 136349911810076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 7231952413996934955016) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 7674737348549831868472) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552966797) (lf 3539287) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 82472901722126) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 130857453863016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 13422362659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 1116992771199516712) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 107762072190996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706483601589)) (node (node (lf 1035923583015338118) (lf 1144013272338382900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1564735) (lf 9372062987713613070400) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 114360215797796) (lf 1827025) (lf 1827025)) (lf 136905708339384))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221931) (lf 17046683688) (lf 131403519221931) (lf 131403519221931)) (node (lf 12101532530700077023300) (lf 8781587002582412951560) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943819) (lf 127555697705016) (lf 16040943819) (lf 16040943819))) (node (node (lf 11678113930) (lf 3309935) (lf 11678113930) (lf 11678113930)) (node (lf 103916265447589) (lf 13690847308) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028197523471) (lf 8560081961807954444302) (lf 61028197523471) (lf 61028197523471)) (lf 62129722499121)) (node (node (lf 10478164998020038557708) (lf 16644333688) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362543145) (lf 1144050653250650152) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 6789149499130388987926) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040562678857908)) (node (node (lf 57728185999397) (lf 918844280247222339) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325167) (lf 5460866824533992112136) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 96768163708966) (lf 1990819) (lf 1990819)) (lf 1720444884563509310))) (node (node (node (lf 2751537159) (lf 3547567) (lf 2751537159) (lf 2751537159)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044945627757707400) (lf 81373255860236) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 114362497499206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 3539321) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508503) (lf 138552693194836) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579145) (lf 8707800029585975410702) (lf 132505178579145) (lf 132505178579145)) (lf 132507057660081)) (node (node (lf 319523) (lf 963856087936163868) (lf 319523) (lf 319523)) (node (lf 516147) (lf 9150666020136072118318) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 107762206408726) (lf 1810635) (lf 1810635)) (lf 140204444672183)) (node (node (lf 8633859947400709554314) (lf 117653516173379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 581699) (lf 7305577260705321746440) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 10469310492) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 91268592222216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 129754184122416) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3178833) (lf 24740957888523) (lf 24740957888523)) (node (lf 131954281685166) (lf 139650057355316) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344237589254090412032012) (lf 8560226075896518934540) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574823) (lf 129757942218856) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188423) (lf 11544059948) (lf 188423) (lf 188423)) (node (lf 135801968418983) (lf 1135001672419213352) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308434414017740820) (lf 96766955749396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68727597867093)) (node (node (lf 1368103) (lf 900815587818102830) (lf 1368103) (lf 1368103)) (node (lf 8389107757) (lf 7896125297933001785398) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 8781442902787499622436) (lf 14832738461) (lf 14832738461)) (lf 1693419988264583224))) (node (node (node (lf 11074084997) (lf 3506477) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 11677319208) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575395639430) (lf 8707691939896383438856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803273) (lf 8781541992974418231352) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828892453707914) (lf 3473755) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 6789140487533087719438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374702) (lf 134156391448686) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825393673) (lf 13690830883) (lf 3825393673) (lf 3825393673)) (node (lf 35737953558569) (lf 1080969471201902632) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 114359142055956) (lf 65426781003799) (lf 65426781003799)) (lf 136905641205973)) (node (node (lf 22542605918217) (lf 100060793167926) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523358271) (lf 9298113886230101524552) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1343524) (lf 843843) (lf 843843)) (lf 1711436585663037500))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155279) (lf 105564659515436) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147973) (lf 130851011411976) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 130854232637496) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3457393) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025301) (lf 136353133035596) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 7674674275065304383502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 111225344864161882050265136)) (node (node (lf 103914386137229) (lf 17046986878) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 900814488709169196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 6789194535126662774806) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69827109511223)) (node (node (lf 57727649128457) (lf 1144024264971190307) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 6051171642093026263048) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 8781478932684030279718) (lf 7047258181) (lf 7047258181)) (lf 140204243271902))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231115) (lf 8559964867118130970636) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 134153707094086) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 138552827412566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 130851414065166) (lf 1728595) (lf 1728595)) (lf 8892402629997261095088)) (node (node (lf 1368227) (lf 1144000075715338268) (lf 1368227) (lf 1368227)) (node (lf 1564861) (lf 9150404814656219037748) (lf 1564861) (lf 1564861)) (node (lf 122060556353738) (lf 114359276273686) (lf 122060556353738) (lf 122060556353738)) (lf 140204310421719)) (node (node (lf 59926403964941) (lf 138546787237955) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630403) (lf 6124994647185017716744) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7674674293757002055728) (lf 15369543845) (lf 15369543845)) (lf 3326217)))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 100066027552796) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687948871) (lf 6789194527430081380360) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 8781695110963702595632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187603) (lf 12214452278) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 8707908114877520871436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 134156257230956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838659603) (lf 12080930868) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 1080962874132037672) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 7674674278363839266836) (lf 134704470319253) (lf 134704470319253)) (lf 68727329169461)) (node (node (lf 56628540153895) (lf 819754099167117364) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953559197) (lf 7822320312737077985344) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 101166076067876) (lf 8523604055) (lf 8523604055)) (lf 136905775554793))) (node (node (node (lf 13221601413) (lf 3506479) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 13422362664) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 107761266884616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 8707800052675719594040) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3154239499) (lf 3514795) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337380) (lf 112163608428616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 6494001589552452780046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946281)) (node (node (lf 153935386165268) (lf 639043) (lf 153935386165268) (lf 153935386165268)) (node (lf 66524279136297) (lf 109956397858856) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248672278) (lf 134150351650836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664461493)) (node (node (lf 57727649128487) (lf 900825483422728227) (lf 57727649128487) (lf 57727649128487)) (node (lf 516143) (lf 9371909869724328706120) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 139104664527037))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 116559775957036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 129751499767816) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 114362363281476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 14362001486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523156041) (lf 101164599672846) (lf 44535523156041) (lf 44535523156041)) (lf 132507192107241)) (node (node (lf 157234323701774) (lf 810737553593761820) (lf 157234323701774) (lf 157234323701774)) (node (lf 105565532897460) (lf 9371846803936382615596) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 7231952421693516349462) (lf 761939) (lf 761939)) (lf 69826975162423)) (node (node (lf 3154468875) (lf 963882476215304259) (lf 3154468875) (lf 3154468875)) (node (lf 1441187618913452080) (lf 7305550239107557474312) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 108862791794726) (lf 7852564549) (lf 7852564549)) (lf 1148553160883421374))) (node (node (node (lf 109960357789828) (lf 3375433) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446953) (lf 138550143057966) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758980235) (lf 8707601870102859120652) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 129755660517446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 139654083887216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 130851414065166) (lf 14430150867) (lf 14430150867)) (lf 7986913395)) (node (node (lf 29140078370853) (lf 136350381572136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 7527172400960118521908) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 135249997512726) (lf 6241820701) (lf 6241820701)) (lf 140204310323383)) (node (node (lf 59926403915789) (lf 1135023665269669972) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 82472499068936) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 8781478938181588418608) (lf 7986864231) (lf 7986864231)) (lf 3293455))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 1144031961552699459) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713432342661) (lf 8560027915313891016712) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 108863462883376) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033287691) (lf 3457357) (lf 5033287691) (lf 5033287691)) (node (lf 132503030849709) (lf 112162266251316) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388921869) (lf 101164465455116) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368016167084) (lf 135253889826896) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954848892909928580) (lf 3441023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 7379508363183486566428) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 7674521155976508391444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662515)) (node (node (lf 125906229502117) (lf 900814488306475052) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 1144013269854961716) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 91270471270436) (lf 1810637) (lf 1810637)) (lf 9372063017957968232630))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 116558702215196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 8707655911099364409352) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 7674728341350577111096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 138550679928886) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 9002677718788222386190) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 2015350) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100065692762246) (lf 12885426211) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 7674728321559367811092) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641320629)) (node (node (lf 127005875364007) (lf 1080962877555081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 12684992669) (lf 1116998268757852224) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 107763145932836) (lf 1827031) (lf 1827031)) (lf 1121531563521933496))) (node (node (node (lf 2617319431) (lf 3326259) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 16107044904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 114358336749576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1507384) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3211625) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740181) (lf 136352864600136) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806735) (lf 8781397854696597929998) (lf 61028331806735) (lf 61028331806735)) (lf 62129856716849)) (node (node (lf 1279072873654419468) (lf 14362001475) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 3825639465) (lf 1135019264605519912) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 90170020102166) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040563618382004)) (node (node (lf 26940786647049) (lf 1080969471201927232) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114341567) (lf 1144050653250650190) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 96768163708966) (lf 1892515) (lf 1892515)) (lf 1139544861982818492))) (node (node (node (lf 13355901063) (lf 3473729) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747652) (lf 5534689831825006821388) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873101) (lf 1605700) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1946329107) (lf 3424633) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 1513271052884099144) (lf 108861181181966) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 132507191877809)) (node (node (lf 1581213) (lf 85767142006812) (lf 1581213) (lf 1581213)) (node (lf 516157) (lf 7896107279136445759534) (lf 516157) (lf 516157)) (node (lf 1558297154291384394) (lf 8781478923887937257494) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 136905775538359)) (node (node (lf 15772000427) (lf 1144026463994478659) (lf 15772000427) (lf 15772000427)) (node (lf 12953526449) (lf 8781289765007005958152) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 1144050655733727352) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 6494001586253917896712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 8781587024572645507120) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564880044) (lf 131953475846196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162573) (lf 7674737324360576057356) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 127557308317776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 10940022812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 864785690750451752) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 8707601874500905631764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1108019665060905138)) (node (node (lf 1026915284114751620) (lf 810743601377476654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094074909) (lf 7896107283534492270646) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 96768029491236) (lf 16980353237) (lf 16980353237)) (lf 2039929))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 963880284776317062) (lf 7305739390291907379208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 108863999754296) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774704907278172292) (lf 3359067) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 12885540928) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 8781325797102559870990) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788374758) (lf 135255500439656) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117659959222406) (lf 13423108168) (lf 117659959222406) (lf 117659959222406)) (node (lf 31339772813353) (lf 1144014369366392872) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 7674737328758622568468) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104933028069)) (node (node (lf 1035927981061849222) (lf 1144013269854871604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592311) (lf 7822338331533634011208) (lf 4362592311) (lf 4362592311)) (node (lf 1810641) (lf 127554355527716) (lf 1810641) (lf 1810641)) (lf 136905574121656))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 12101532526851584983048) (lf 114358336749576) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943787) (lf 8781713129760258621496) (lf 16040943787) (lf 16040943787))) (node (node (lf 11678113926) (lf 3375473) (lf 11678113926) (lf 11678113926)) (node (lf 103916265447573) (lf 116561923440716) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465414) (lf 96766553096206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129454063665)) (node (node (lf 10537312397) (lf 16643981379) (lf 10537312397) (lf 10537312397)) (node (lf 66524816023593) (lf 7379508371979579588652) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951430) (lf 8560036930209727168534) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023543)) (node (node (lf 57727112224777) (lf 109956397858883) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 6493884492663606050824) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 7305739406784581795878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1720444884026638398))) (node (node (node (lf 4899020807) (lf 3178821) (lf 4899020807) (lf 4899020807)) (node (lf 62125695688749) (lf 109962840309806) (lf 62125695688749) (lf 62125695688749)) (node (lf 1044949476249747592) (lf 8559955859918876213260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 127556637229126) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704491029) (lf 3187075) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 139652204838996) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 8781587005880947834894) (lf 16174948557) (lf 16174948557)) (lf 132506789224625)) (node (node (lf 352291) (lf 1080949679992627228) (lf 352291) (lf 352291)) (node (lf 516139) (lf 9372062977818008420398) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 108861718052886) (lf 1827027) (lf 1827027)) (lf 136905775440087)) (node (node (lf 1417261) (lf 136350381572174) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 7674512142180183867400) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 130853695766576) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3244369) (lf 42333143932939) (lf 42333143932939)) (node (lf 131954281685164) (lf 105565330604086) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827885064449117683724) (lf 129751768203276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574799) (lf 130857453863016) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 450583) (lf 11543273516) (lf 450583) (lf 450583)) (node (lf 135801968418967) (lf 900815587817930792) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509764628) (lf 96766955749396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 68727597867061)) (node (node (lf 30239724216359) (lf 1116988376039227438) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107741) (lf 1144014369366589494) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 96768029491236) (lf 16980353181) (lf 16980353181)) (lf 13872496543863466164280))) (node (node (node (lf 13221568645) (lf 3359023) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 12080021544) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 8781478916191355863048) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 108863999754296) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 136352327729216) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 7305649321597894688782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144046262788341934)) (node (node (lf 3825377289) (lf 13691543628) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 1116998268757737512) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 127553281785876) (lf 65426780905495) (lf 65426780905495)) (lf 136905641205941)) (node (node (lf 57727112241189) (lf 954863182198366262) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 9371900862525073948744) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 8781695104366632828964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711436585662906428))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 109962706092076) (lf 131404458762415) (lf 131404458762415)) (node (lf 110514274869385) (lf 1114120) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 134152767569976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929432590) (lf 101164599672846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488510795824)) (node (node (lf 990895282651824268) (lf 17046683715) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 136901614297269) (lf 7822320301741961707564) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553853078) (lf 96767089967126) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66528440148023)) (node (node (lf 57728185999369) (lf 1144024264971190339) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 6124958618387998687240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 9076626837863919976486) (lf 7047258149) (lf 7047258149)) (lf 140204243271870))) (node (node (node (lf 9195012228) (lf 3162439) (lf 9195012228) (lf 9195012228)) (node (lf 35737416605737) (lf 117659421818926) (lf 35737416605737) (lf 35737416605737)) (node (lf 7181295691) (lf 6493992581253686394892) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091597) (lf 135253218738246) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 139652339056726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1163278) (lf 5839167571) (lf 5839167571)) (lf 1085498367919390896)) (node (node (lf 1400995) (lf 95668450738216) (lf 1400995) (lf 1400995)) (node (lf 1548467) (lf 7379562419573154644020) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 127553416003606) (lf 1810525) (lf 1810525)) (lf 140204310421687)) (node (node (lf 26941055082509) (lf 139646433083459) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 6789077433839769534472) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 101166881374256) (lf 1892455) (lf 1892455)) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834057990151) (lf 7305703361494888349704) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3490133) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 116560447045686) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082885) (lf 5534689832924518449166) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 1933420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838659591) (lf 12080144436) (lf 5838659591) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 1116991671687872552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 101165002326036) (lf 134705007206597) (lf 134705007206597)) (lf 112434676557187077582389300)) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 7896107289032050409536) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 8560118002699601379364) (lf 778327) (lf 778327)) (lf 136905775554745))) (node (node (node (lf 11074183301) (lf 3522863) (lf 11074183301) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 13690830888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874311) (lf 107761266884616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621465800) (lf 8781587028970692018232) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 93091568025198314593337364) (lf 13422411848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523139655) (lf 6789149494732342476814) (lf 44535523139655) (lf 44535523139655)) (lf 62129856946257)) (node (node (lf 153935386165256) (lf 14228414548) (lf 153935386165256) (lf 153935386165256)) (node (lf 8120639543) (lf 963880277192015912) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419007622332438) (lf 1212436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139104664330421)) (node (node (lf 31338833174537) (lf 900825483422752832) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 9372081006510169096264) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 134151425392676) (lf 1876131) (lf 1876131)) (lf 139104597410012))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 135249057988616) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 114362363281476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 16107044942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434573) (lf 7674728318260832927758) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107217)) (node (node (lf 157236471185422) (lf 810733699330375708) (lf 157236471185422) (lf 157236471185422)) (node (lf 1116998273120780468) (lf 9298122878036193493036) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761931) (lf 7305739397988488773654) (lf 761931) (lf 761931)) (lf 69826975031351)) (node (node (lf 7181033515) (lf 1117004868713644108) (lf 7181033515) (lf 7181033515)) (node (lf 12953575609) (lf 7674485120582419595272) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 8560226090190170095654) (lf 7852564517) (lf 7852564517)) (lf 3162371))) (node (node (node (lf 13422895238) (lf 3457353) (lf 13422895238) (lf 13422895238)) (node (lf 11215908654132681343016) (lf 139649654702126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15772246155) (lf 6494001588452941152268) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 9076870049835984470086) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 6051207677487115059220) (lf 16309199059) (lf 16309199059)) (lf 7852679251)) (node (node (lf 29139809902597) (lf 139648916504616) (lf 29139809902597) (lf 29139809902597)) (node (lf 1466539) (lf 7822320306140008218676) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1228822) (lf 8389369933) (lf 8389369933)) (lf 140204310192311)) (node (node (lf 90671650296583557193433100) (lf 1144030862041055299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 6125057697579801018376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 101166881374256) (lf 7449927751) (lf 7449927751)) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p32781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aca807c60b0c7121062b985710a9d209e01880768507067c1418841104d40361bc825ca01700c403c500587e600f48025009862204aa163c2cf058e0e02803c14f02d1401625984109fef179c7fb45458a8a15d2801c7630b9d0c663758638862b0c5418c8380a003115431d4fff86060c241c048e190be238243ac175035d1f9e3f388749ffb183422a85e70c793fee29182d50e9102de00d80b69ff3191c3444ff788aa18da7fac30f035d10061f5802708013fce32386b29fe31b7430486b29fdf1b747a04fed901220527f5c1eb070104360aa810c9fd305b430282f3034121e610d820d070121c643888789fcf1e1c3c486111f013f962b884b49fc7087c25980b29fc318443c685c90d71155e5708af90d2e2c022aac5550ade155a79fc0691e7d3f7e27e85529fbb1c0c2f885ce903f0fcc40f432787ce05a2192c32506f60c9a7edc743054e1a3a414c8290ff7237c3fd4fd9801a00240934fd7801204a2216c3f508593f56031843085cb1dac3b6812a85c30b941bb82e09fa73b0c0b04f2580d23c927e8c569025f0f2c3ec412b825e00540954fcf8eda147a7e6c1730076062a3a6c353069a2dea3a3c0d702091a3e3a685bd0e8d1a2e34785bb0d153f2e27584bd8b0e12f2419c8d710653f262fa81928a37146c2ba4fc7811202ba7e2c7030be21d127e1c30b060a0e027e0c3c9063d3efe06b81289c7b38ec71f86bd1c793b3e76782449193217c4644fbd81ae042a707c08901651e2e38187488f0f1e1c2e1878a9c1b383470786bd1c1512761e2849c9f770fcc2c2858708293ee6486885d86e621b442e485591d221527dbc08901613ed627f870e9f67022406448d982ee0794010442387da108a465c8cb11b13ec615183809f5f05d430a85ce9f5b3eb4549871515153eb638b871915d9211646f8844908323bc420489590ee22527d5c1e304b93ea62878fa791f22276474889c9f4b182431c4fa382d620940c14fa187620f527cfc38907ad239e47c87950fd71fac4734f9d87161ed21ffc3eb07fd21de4778876830305ac0c04f9b80b201e27ccc3910f693e5e0f18380841f083c1c04f958e0a15d27c9c73f0f8502e606b8106816b02d400580b89f23163420184b69f1f16ac3bf87d89f1b0ee408b81609f170ef406181629f1318d427686fa9ebb0ec47ae4f878e761ca42e74f85872a198c3dc4f83878e16a43ec8611073e16243e2864702113e062d48f7e893b078c1428262892f125c2af849c91a315fc32d88d09eff0f1c3ed4f7d8a7a3dee4538816821f164c3e241098f861f1438185eb0b9d0206084800d021d01fe040800900fd3de6020840e9eef006c00a80c89eeb1934240443580ce10d2401c8e9100510d61fa854d0c2e10d27b9c3cd0fb93dc62f3840c9edf17a431d4f6d82ea0c340d7451f87961f5a28cc5190a3e15d27b5c1750c1e06b27b4c5e50c713d9e2c581689ecb0aac1c04f638b1a12e27b0c3f508b218342194f5f85460c827aec38b07b1236e27e8574896317b425884148fcf1f9c46d4f5b8a8e15d27acc4531e993d5e2fa8043082123c63778294904323c44104f558c1a3d327a9c0d907013d461278249070110be1fa842e9e9f3cbc2364f4d87ea10c27a5c6130c36097a79fc3f51e7d3d2634882629e8f13447a2c7ed10313d0e0648ed18036049a448ced111213d0632386ae9e7f186c2184f3d8c3206ba79dc0dd024d3ce606b81269e6f03fc07c80209e6b078c1314f338b1a149a798c6171e5f0fd421a4f2d87ea186c21a4f2b8b0e13ac25b488d92062232794c7030e85213e2c384b68fe31fc44274f278b120e943e2487191e221c2792c61b035d228e48188a28fdb1fb4448483191ee20c2455c8bd1155229e3f588a6904b21d445d88249e470e6c7804f21909623a440548c790e223c44634f1f84ea29ba78ec71707221eda467c8cf0dad3c6e42588e911f13c663f5885505f13c5e30886ae8c83078c12f463f8c7e16e43204f158b8617243574f138b7216ec3574f1187ba23f2787c0930caa3c02480c6110f091b6636c88cf9202240c4674f0d9dc6197447d86d711ab1fb446a4ee387263b8a785cec111e53bde1c78ef69e130ca4783c37f04cd3c160bb817907013c0e2d083b50d2e3bfe77f83d69e03078c1144eff8fde1f3a75dc6971d753b6e76d8ac49dfb0ea434187c69df7002c0644ef980be032277bc5830e2e1eda76ac3af1da93bd676c83d69de7218c404c8f710113bc676c83d496b70e2c1c38b5a909323dc4244eef87ee0fe42ba4eed89ee144a775c4f70a793ba61628ede9dcf039438885289dcb0fd4309806708613b8e2c1865d0f713b861518edf83c60e841c04edd8b06052276dc27b14ad3b6647a88629daf030c55f47f38fe6228c29e4ed585360be2769c5830f6d207e2f884128d6f207c47788268d6b1fbc1ed40cf8d6a170435b40cd819a004c06748bf921a0f54435c7f110d520fe3f8883e8fc31f8445f85b69d9f3b3c3e74ed191ae2422767c9091077235c41d4837920620da766c4fd0a51234636b87b911a223d647b88f49d970f64764c1631d8f2184409c90310253b160b18ec39216206e45e881a9d83240c4804ebf812608a275ec3a104493aee1da85a10f9e203e1ec87ef9202240c43043dd8fde203a1edc3dd06ce0f6a75cc47b09693ade19b83af07b5) (ReplayFast.packedGroup 6 0x124a88bc38d0af2027407a814ca22b3c4c889c6090c75444641f8892a21f1fac47c510d8932442e443880c915722ac48550578c2e415a884c85f11f9441e2f9818ca20b23e43f5879aa20712042ba51018cc63e1404e90ff91f6221c24c50fd9012200287dc5290a4a43e602088dea1ef17ac3a285c90d0943d601f818aa1e704443a78322a1e317a40c650ef80ce10ba015c5e100553b5622e8ed4a003179c800419f8c0e067a876c0d90559434e8698380a1d7017c09450e981b60412873c5a90fb143960319052a1c717243a450e18b86406286fc03b031d152e2fa854a821b00e408650a78bea010c85350dd835a3b8443a50db807e17cc16c8190a1b300f420750d78bae00aa422c5f5008610521fbc08d07ed0a064228280a1ab17e422180250bae01d2869c64f03d943462e485bb0e91433e16981908a97010c20940758a9601d2866c49f0ae93d0e0208f42a1971264864c88710b53f1e0a78fc6a18f0b440c850c580ce3d52861c5e107fd42ee30690baa18311ec32950bf8c1a18ea85ec2a3064542ee22c8f8aa173186c0d648c7822e2a723fbc7df0fee027a313c3ff118e189a015c02b03ee060285bc89d110142d62f98190a1670a8c1e48322a16315a42a950af806a01f2856c3a11e0142ae2f4818e91df13144774283809a08d42fd8282a1533c2c3e750a790ea06b40c88ee1031d42962fa8190a1470df411450a18dde18ea84fc5f5031d427610b818e88630174218509b806a062a84cc03500ed425e00d810aa12b116c03c4db39b66351a109c7230b9d022e109864b0115424e1e183e89b2b1b3c3618d94a1230a8c16d508f83d6173a846c5eb0f5d422e39c873708294226186812aa10f148c20a50858b821a12841c64f0117022c0f648d78c22235a840c7390a4941fe30485e30dba18e283ec5e30c7141ee1b1904506c941e62f1900ea0ef087c37850758dca3e92839c5870b61240e02c8902a0e30f2c1c04f159e2a1e32837c5890f7d41b63098f2ea0d721644034903920601da834c5850a4d047608e87dea0cf161c25a40fb81f6038a832c119022e2e3a831c3750651001e00380c4a0c300dc82fc5e70821417630587a10c793f7601b805d00f136ce29b8db29187182c3ce901e8ff7230c6cf8d85037a3632003c7fb000d225e2938573096d21ce44b88729f0709ec75d4f438a46207a784c05d085d3b5602e88b89b6f11f40484dab87923c2265dc7e5105532de02c8f9b1207003409448f790260582477c5f90d9e108c44a84e691d31b3c3638db691c31ebc38187ac91bf17b420848c5918a32dc2638daa91af3c543c148c5898a130c65d4829818a20a40cf48c3918636440dc8d88918707040e98d829183094c30a81ac917b020c11e88e1034522ee30d84329173183421948b780be3d0a45ac05700ed0c662f1831891670fcc7ee489f9f063e020c1c16b030521b61968ed4834705b40d1419f82da067a210c3ed08412076436881c902321b44084847917a211a444c8bd113d217e45e8888900b22f440242a190be0a823f4c85f0fd111e645d84788fcb22ec3f247fd91761ff2443c8d7110d21fe46b887e909723a4425482f91ee20ba3f1c8f70fc5221647b888490b3240c42c48519206214244bc8df112d1f7e47787de8b6f23142db48b1918616da457c8c10b6d159e45c8566910322cc2b3485b916a159a42cc8af0acd211e45b8566905f22c42b34479910211e21b9c85b06e51f8e42c83728543211c15041e1905e0782003c7e3000d1f7e3ef80068fcb1f9400347e98fd2001a80dc61308593f56027901a9f9301644134f8b87ea3f527bac1731f910fde1fb8f749ef3168c7c54f7187e63de2258c3f309613db61f98f708a0f01947b641ed82ee07b20d6c175035906ae0ba81aa89030fdc240419382e6064a0c8c173032106360b9818c831f05cc0c741a982ea06a2207c3f3081d10561f9841488670fd421942ad82f20ab21fcc3f90a0d062e0b9818a9da70e5c769441187e61042206c3f308193cf60328f3ca05f185c8174f8f87963e3a7abc3f31ead3bf62c98efca0b70dfc1be8320a0b313f42a7422d8e061e32113c22706f208b282bc05d1e99415600d80aea0a7184c7a650518c8e1a12827c05b00ed413618d8126a00b17b4802504b86ca412614a8edf052d411e02c8076a08b0a5414b8ee187923b82821c05b1e5920b642f882ca08300cc7cd503f88fa12e281ec301070140ee03b800b019540e630886470b9d3cf60ba831d1e793bee77d8076a06f05d41878619035506be0ba81af035a0c047a84f2d82ea3cb244dc8f711353fd63cf8ff4a06b3bcc1e94521843e0a5a28dc5210a3540ce0b6823d033d06860b681a0a063053c0824ffb80c63cba7fac7030be23fea796c6191fe9232632485748feb01a4796454b8fea232431345458a961512817c3f500ce1534219502d8b1a14a2815d0110c7540a60a19027879e05a2286c5dd0a1a1c823fcc7f7018a23bc3fc428382da0a0a42bc90310ae0dca812c3e7052d3fde3068ff6a0470e841715021815a041a80fc7030f0540762f186470dba1a2280dc5ff099a108a80cc5c90d6510c61fa860d08ba10c2792c1751e49238641480c48ec31d84470882c8a5f1dcc192452b8a5615ac29750178736088a80ac7730aa9104e1f98412a02700cc03b50118b76)) (q (ReplayFast.packedGroup 6 0x47da830c46320c122ee03488ba9eeb010c7ba5039878e3dfc81c87d8a50b0f044098ec10b4a49ec0b0874f0222154a908c58124214a0e2c0903524214a067ab9005044549fe07f8156a44f0a8c0809226a4fb169447988ff10263b044358163239e08e47ae527b87821f328a6c3970b06202447a8149229a3b4a93cc57b01de0e5c0a4511d8b3a447293bc7670ee219ca097c5a9025d49d62c384ef0b6147ee206859523f549ce2d288131d82058417687cca4e30404937c7390a5149b602b8260a4d70d441ed4f7d9efa0582934c59f02320582933c4750af2159a8a4c7330f81022612f826301124522898c3a122620b72932c38b2255421e2c1814aa0071a0c08742fd879a1aa43eb42fb8b461f643ea83ad0d2245040b142e98ed2400a0aac371075e0f4c174823e821b0bf41b682fa816f00e40aa80b702193336020908697b32f6466681d5038632f2666cccd037633125eccbd717b206f45f152638c261aba930c0091e99497e2018470830317840178180a4bb01847d9525b8c1e18ea0c0c3ff104a060292cc0f101de286a90fc453243d495e1ab812aa49b00ec92652558086490a929c21921e1494610f84af0169493e375860f1dad49362f78221031d403e3d0900ea49700d492152498dd6178c34452478dd6178c85f52458c221aca921c2192395433e2f990cea48317a4850523f94a2027454346b78d6e060212cc259019920a611e8601098e20a291ec5a502c521ce43983fea477160c1cb87b8a4733de491bcec707ad42e603490b8a46b160c3dc48ef887e23ba86bc5a522fe3b0c7c64ed78bc618ea411ced714dd0a0686b828110453e9e0788fa69fe3191c7f85233957a288404e8a56a463285451f809d146548be391870ea45b1c8c3e15229a45248ac52a826f156948ae136827514c148a653c8a4f04f629b2913c35705bd489604e8a4ea447172434650d58092435286bc1c921ad488602087469f5f191c7d7521f8bda12ac208521d8e621f0a90dc35902d148662e0868c9f473e8c1ff48438dc613ca410c8211085485e1d983d6a42b04640af4f938b1e0e947c952138c3601a48535211813a052a339c6670ce6173a907c5ed0bd61492906c3ab0b2e47dc3e287232405482e42a8864a41319342ba520789fa149a902c1e904c5480e33886650b9d1cf6395873d0b9d48062e185b90e9147fe23884690c1a3cba8fec42508cd47ee2f88f43082602a40ab42098ae615c42a9420384120dac1014ff98dbe3fe2734c4471cbf111462d4c3f9cbe30fc2258e68a3f3164439891f69f4f15ec38e87bb1f4e3bb28fbc3ab0f8546de1e091b69f0b165c7c251ef870e09b48f751f58bd61a1c8f9c5c90e950b061b882c0890b15942428510a3e30f34132c76b0b561f62130c26506fa09828f7c1db040947b627b8858a3d71aa48f15183a3061ee28a7d05b04bd241e3e68907229d47a613d865f233f137c8cf514f868a453a8f3c7531dd547962d491e3879a1f6a122c0c30d3a09128f0c3d523bf1fbc3e64bb58e2e1c645da51dd8b121f128edc6190355038e28280e2a3b30e7c3e251d78ad6154a8ddc5a507821d7c8dd51d5813a08128e9c6231d59474634c91cf878216943e751cd871a05f41a482c2a39717bc0c751a981864446122911109a94536072914ca22f0e4c88b871d102223fc8d451c98f861f14871c5eb21c61a228e3c57f0f7147163aa829b1f721f328e1c70b21d947063a991bf91ce3b4a8dec795120e1f328ddc12123731f448dbcec302c93d2605d8f48a36b46bc12251b38bde06328d8c76d0fb1214e3f1885305e946be40d883ca35b46a4788814ca35717cc2f787c6a353198c2bf87ba9f0b0eac3e242bd8afe3e120f8c37103e20af28d3c36d057d469623a8498a3471ccc3e151a18bd63fe28cfc3b50d2e1684467519d8ac2144a8cdc1a51f81466633a86690b9d465e1da915b8b3a456a8cac3b50f99457e2d0915ea25323fc894519387221c743db51658b120ea42d483cb0f8a1f643ed866d22c945ae1d4916aa323168c1e0915ea31f0d0413e83d4a31b1a643e7518b8ee6154a8c4c2a305bd461e3989178a30b15c425c5183908e23f28c0cef10f6d45fe2d29118a21f15ec3ca910f0f6d45f676c87b8a2f715cc25c5179875245de2c487c2a2134424249517588ea124a8b9c4f50a4945c614d916f87223c6c3db516d90aa205a8b5c589228945a62f88410a2cf18540d551658c2204228b1c1b51b91458640888a091db21ac476515f8d2e1f3a8aec8f50f6d456e3a987cca2b3168c0618164a2af088c8aac5ef0321454e1cb85830caa1ee28a8c4fd0aa1453e38c8794a29b1c4416f42f7832e0bda8a5c47509a945260308020a28f1c5438b8b7ea28b19e43e2514385aa1a3a467c8cf0f9d45067a284d49e2b184478a51218ebe0a6c890513f87823b143e6513d8c221e0a89dc617085944e606185a30d3a135444788930fda20bc40e890902ca14d43e848919122133a899c5a108ea44ca89bc69d0f9d44d607681489e373c6c15f51338f9e224426a513186fe0892897c4fd0a4944b61be8224a25715ec38a87b6a2531c5476950199fce184480c49078fd6241a893c90509ea20ba892c8471215448e44e850ea2433ee43e8511f878a098a88ec75f0f99446e08d82f8a2330eec3aa87cc840f0ac410350c9a192) (ReplayFast.packedGroup 6 0x157429e53db884a11ba9ecc1e9014636da9ebc0b302ad4f562f485e505c14f4e34880bb04c13cce27e818988063cca07ec0fd03120b829e8c06504c14f3e0bb817504bd4f3612f81e901911b4e46a86d2990337ec6c681fd19014e9e1d192af02024e9a9e5d16d05e93b168e783c10b4a3b1292ec26324ba097a9e4c2db2746063a9e3c0571f654f163af87d0a7870a8c39b8727251d4f0627e93bf8b1a100c29253bd8bc618e4343c5c10d0d4d8676093610772204c760923d05e202ec42b81d904c54eee1e2839907d10bc61dd85a524f60bc40b053b984c6097430ac61510e94ede1d291a291b7163446d53b5904e00c400980aea767404c4138156a2371d5c88d53b18a0a15d29d7c38707b14eb640b93ab900604f29d4c739274316449d053a7a746437c16d530f8e224c3a9d2c8f30f7143ce2d283c110263b0487951b1879646c29d1c2db0be60b7a150c2a10b6d4e160ed938499af0d4c66b53a182023b329cfc57f0cb61eea1b9c81b06e54e7616e85ef25b94e6e1ca912a8273205c4018138a733242c3e853978c6a1eb29cac90b103649a2978cec124f508169788204a7270ed41ec539180be049a9c7c6350f5d4e3676c83d8a7173b647694c6386a6318a8cec80710163b0444e919d0f9d4e262c684b4a70f193c1c0534d81de4d329c2c69b23694e0e1e383e883ff4bc40ff5381839a37229aac81126a92ffe6088bff039a305a9bfc80d1066080a9bec56126f7226c28953798cf23e129bbcef307ad4dd63ab937189ee3df62cf8f7ca1fb43f40a053298afa4dc28b1c82700624ca2600cc011b22458c6124c019802070c0e78d82a6e715f41c4937181de05229b7c05700b60972896d12d07d14db66158dcd036a365a600cc01036e303a9b5c0ef1dd94da61e2828507d14d9e8098033002a041a9b2c60f0c714cfe305933f0f094d8e0e881d50376374a9b0c691239d4aae9558816a6bf0e5c76e535d8c521eb29adc5030eca1c9c1534bfb8ebe046c5fd4fd3878216947e991cea6b3316c0e48c0c9837306c61581bd18b54d5e151831ea66b024c99a4d179856345c0988d5aa60b0e5c2c19304a6ab23fc3dd535380b2049a9a8c809210d4d3e1bf8222a63f4c7c60d52958b224a525edcbd517b607345f153438b0649e40779342a69b0e5c76e9129902244a29a5c1171ad54d261fc8574a68f206c485927aa23b167c1e0911d02423f4a9a2d3411c994d0e8b08eeca6834cdc0e081bf18b54cfe2de8638a67b0b2c1c0533b90a2201a99cc8fd07ba49e299bcdd91836072c6c5533587ba421a81dc05720754cce7238d7f026a315a998c03104454cbe1e283e8a65b098c12e86152657016c43a5329802602c2993cfd9208d4a2e33a928aa64b045c17c52af8b224aba991c5a51f194c862bf848f0f714c7e60681b718b54c761d7833707ad05160728144a6370e2c3db47dd8efe1f7298cc73323ed4c5e43083daa62b19e48a441458126051297ec6110f1947be8f7838710624bf2989c5ef05c54c467778108a61f05ec16e530d86fa08aa985c677021d44de2d09136a6134a9448650f3a4f643cc0b0530782f24b62939c3b524e53d268e78f4924794c163dc8f11210d4c0e2b49184a603079c1c052ff8742061c39b82dc85df204c41b82ef10ad49ce47988ff24e64a9296bc0ad25ad4bf643183d8a5f7061c39b82e09d97167c76552f99d8e058297bc8f50f714bd62c1839725ea0522887c715221d4bd67888ed2a5e747bc978c833101906b603281ac81ef03dc07e8020a5df168c7c652ed9d8e0572975d09f05b54ba677983d8a5cf163495952e59d8e0f62971c3b306a248dc93450118b724042810c03920414b8620292b6a5bf0dfc1bc908e854f0a9c38752dd85ba0b7c01f818ea5b70ebc1ec52d9854a00823d3c7370f4d3b7e1d08edf1e0a0a9c2e752978b1a100c94b8524a36b3de41de91b485df08fc177815ca4db016c93652d78b2a055a96ac09302ad4b4e92682e2a557200c09f477d8efa4aaa968d2b7001200dc797846ea59f07a413352cd807a11c2847cf05211e0e02965c03b215501860308874a5933bcc1ed52c78c6a1be2962c2a707014b0e090815ca5830e0478281e70b9d4ac61d092b0a57f48dc7c652bd9d8e0f4a95dc03d08294ae638485cea56f11c4233805d1e5d3ba60f183a11dd2088a95ac37104814ace20184b4a5630894162c2c507014abe0808156a55b1ab42e752ab8eee173a954c4ff0a494a9e0f390c0a54b21ac1eb52a38766058a950c3a7015a08a294fc1e70ca54a7640e9266a13b00ec84e529b8242167c0b0529991fe21ac93552978ae612d294ac3a1020202b40ab51c78cb6471a949c101080614aa948c34d07b54a3e2e7885f034e0c82946c2270456078c14a485f8ece1dc42e7483590be20d2945c3a1050e061c944c1e3044920a635186a70b9d157e0268828890b157c24241f1871a07c2141c1bd0505489e39c9226a3f717c48fd518d877e4632938c59124e13e9e1c88fa6a42b167c90a513f8b4a44fa89ac38f226943560e790d49fc700f47f142a182e20a820f0c16f03c111e61f78478a4230e4c908527b8b4a49ea88ec3bb223945261d29148a10f0e5c84350c3805e430a0cfc055033d464e2bd9192a003183480043198c1e0c62666c5f11999427e021909ea50f0e7c8ee51f78b2e))) (q (q (ReplayFast.packedGroup 6 0x19c433b84149b0f361c60a81b11809361e0e381bb1b0d5386208800f0b9d0a9615183cb063d03ee15280faa43316e490c54df87660f62a6bca6b253629da16ccf5705b10b4616894d685b3149c16c8524a9bb483c34654db947a2aac1388a6ea5830e84960534590124842740ce6d1d02110c62353418bda103295dc5ed257542be02e90ae9d930ecc76442c5859a0b12838c2a320e12ffe9a2934129b606dc0e78bfea9b7300c0e18d849b5f36bca6d81b7039e3052a6dcc050386361a6d7cdaf18a206d46f24dc98be21d0a607d4db1b8237240eb8c0ea9b7536c61281c11839536e0e181bf1bf14c5e4099316a9b329c41368a58a97f4a6c54b4b0fa97e2c3aa6bcf5705a614aaa64c8131f194b6678292d9070152f676c83da961f29b4a5e94c9161d535611c94d3846a37a2a68c23d1c2d533e2e185b90e854e361c5938d26355336932838b1de9532e47a82bc9907320c0fe8d8ea99309ac51d54c7869a0cdc51c54c59bee308c09b8d14a97f52fc52782771469530e1c3838b14c9530619f8a96a97f09b41388a32a97b09ac52a54bba8263fb494d423b877a08ea9fec72527f952e69088ef3275d32ee2c78cbaa6ff027432f937f242152de1de9268a7bb4f7478e46d38da624228d0d1f723423e129e5c5eb0d114ad6991881910761a641398197256a4f2aa5ac4f50ab1515e0be82791b2d0aee2c78f870f8504e614d80ed05764f2c0da813885770a6c1c780ed2646501415d53cb8782045c9e55235872e202447a9087246a024ca2b54b382324eb493454b18e32500aa57d18d1e16471aa56c58122694f2e9e593228477204c428885702ba08ec17a48398d32169414d83bb04de51ec0ed8905102a20e2a55cf0b0f715226a008ee2907320e43e89489048152a63a786910fa90c061c0830104b951f61dc947ca94f17cc3a2541f9eea064c2f784b4a7af006c00693d6a1a7006c15490d281bb0c5c06e486d875e21b277dc0571df54ae600580090191336677792b90ae92f6e5ed81d7283d32d665a8cd9039e2f6a65fccbf196a06dc66c54a58cfe1cbc3e054a3a20e46cc3df40dd81ba528638582aca2db0a6c19ec3b922d90bde0cb833d256a0bdaa4fc5eb0e954b5e1d392d6a93b070c6e6527f8b220e9c053927ea937019479d5499836e31229e2c3bb2789508e1e49422a92f204c9345495a20e46cc3e05493a02600cc00a810a82730eec2d2811702720582a48c39f287f0f0ca1f548f873e4872a3cc65d28f152361c282bea91700fc111548985e60582a43c38b0f713c6e78d9476a90b1d94281854ea9071d943b79198846308c417a548181e23bb2a3fd3230eaa51f640b8855264951ee0ed838d0fc551e638b87b4a54319ec950532585360cc4992547787221eea079c0f3057d4e561e0939522b551d619882bea12f002c84b5473814e055aa38c8f5238d51be41887e305620802a36c1191ad551ae3b987a8a8d33e543a550038752400a916c3a92459519e19692bca8cb0ea41c0486d865a21b2a31c2230c8e17bc3425403871e500ca0940c7803a005c06340cb8036005406554618ed63f7aa2fcfed226951769049244a8b70cc417c54598b761d12a2bc655044d51567909134a8130e040bd8299071e03b4a049134a8a71c3428282ac848f0a141e2839b048d514607282baa59f0f04967544f85560c82a26c3c90c813bfe1da8efe845b1eb411687ae9a6b313c69a81311ae9512e00d80b09e93204c7608f48a2df1c742bd80f122dd51261c2943ca78b16749e254478722471aa22d4131e22464a952c3972549510e1a1937722694a96482890d280e4a92a20c7730f5950fe1ac83e8a43b163c90e540381ea500a76ec80922690ace4798807071e3b741598ed2a84f509c430543d876a50ee1a283d6833f0fb40cf543590263b0491e91cf017650ea27fc4ff0f19164e2c99434a8771a4413354398e061e12a1bc39f0f8550d633e87dd8e5e1efa109c3cb0fb9043e2c9810f0f8619ac33e821299771cc43df419f80aa32ec0cf53aba756202aa03c397280d2016905941681e7201442640e981d203cc3f4543387660f4aa18c31304b950be0f18f01285b089401d942b8bd20642a14c2ab0e4a3ed2a13c813247950960e78df8a847204c76090f306fe3d22123c1e31e1e241440a8f488487091c1b78242a843179431c85c30e89507e0e58cb8a83b06242b98f90a417204447f8ef690db482c436541b8e6a1c9495654198bca1d2aa0bc5832269482e90583d2a82b1cd43d75413871e15f407a8148a81f13f4a075411875e0f5a787c3970b06202447a8f0e9e930f047a4540f8e9e154aa06c03302094a6e1dc929a9e1f421c78787b8a817037415650a580864292a04c80b10960aeaa03c80911ea3b7415c8ed2a2db04842cf82f922da0582997c289265d50164258816a8073c8415f540191fa0f7489a53ff801a005403b53fd8e6a173a9aac583072e4d5484353fba6463fb490852f1a5e221829fcc3b522bd4fde1c38200a55b1aac95653f58012041a9f9c3a5273a1f1a9f8c2df007e0b729f7cec326454fb6009800901654fae2d283c102c14fa61d2873f0b1e1f1a91ec3c124794f9e40888aca7cb10dc861517f9d8245fa9efc62327be44aa9f1cfd91f354f862e18638a59f0f5c76393228b8b171430892cf00414f7e38a9104a7bb) (ReplayFast.packedGroup 6 0x21de06193848fc3182c31d47cb874a16248d147c18672504234ac3c70fb1195e08b8f8d06624eb2197c32f1cf1164e62b81371a7d0ade99b81bf0366303215ac2b5056e350a197cc57087a399a158c47b09710676231807e83071dcc0934181842e427a0bfc2172595047623290a0816f554c030c5e71cce315c3d0863300c25534723402f805e060a03ec17d26fd018603e95430bc617a4319879d00c204745d18b311f0a452465d93cf0f82164c5848b77173a2d445cc80f502fa027432f8d0f016e31f208ec06100fa178c319811d16864f3c2c98b1102fe2cea08ec79d0f4218cc2f485e300fa0184ab081812292391c5958b43066a04748a4874f0ee61db41518bbb177e4bfc2ce834d076a2d6c8f0418197064f3c2c98b4f16fa05fe32f8e9e823b2e448a48b7280c301f4aa185e70bc618bc2f486330ba21e843ce860b16f20cbc08e806116362d0419a8b7280c30474305879d0f4218cc2f4862f0bc6179caa1807d16f20cbc1c585d10e9e05fc1a080611c56395c7288da5076a0fac389865b0cae05ac8c790c310c221bc76087e10d2a1f2a0bfcb25065a38ac7288da50cb619740c04061823a01f4305879d0f4218cc2f4862f0bc6179caa18b79065e174413e83411bfe38ac72b8e511b4a0fac389865b0cae05ac861886f10ee1f840308dd9033a05fc2988b3480c3018479291db19ba38dc1298fd51ca905fe0da860718763b5471b411d8eda1dcc03e860b0f3a1e8431985e90c5e178c2f3954316f20cbc3a7811d170a2c6c5c0827d16390476319876d0ee60b9c305879d0f4217a431785e30bce550c03e8b79065e0e2c3a789bd168a2cd44eb89d504fa0d041d9859f07b638ac72b8e511b4a2184431865b02fe0ac440990c30fc605840b1886f010a047c08e49bd87160ed44de8b3f069a4c2493d49bd963a26f4134827504f609f458b8b11074e50ba4dec3b50b3a2c748ca827d254a2c12197cb77065e1db42dd85d1137a2e945cd8f130d2e36f415b8eb4937b2e944df89bd1c56395c7288da50e26196c32b90c310de1f8434a86af1ca90cbe5988b7717120cbc7234b798ba22de45c78b8916620abc19d8b40971f0a8c97f8b510cba3a7a5bcc2af0ba22cac5a08337069a1d3c59287730eda2cfc58e8b44968338ac7288da50cb619740178fa2966b2cd43b9876d17792cd65c7876b17252cae134827b04fa44c45884b1d876a16748ef939280fb550c31786332ac601f45a0834d174101f62f38e6700fa558c58e879d0f4217a431795430c162cac15195071b6a07148248e18965736d4aa481b3265637aa03ed5630c6601f4aa68c5680fb18bcaa18b352ac61e843ce85e9163a541c170863300660cdc03e834d165501f603e805900b64d5a58ec62f2a8655945bc8b1d069a558aab3d309232955963d09565068e391aab2c62f2a862cd41a195638f42391aab0c3411c8d557e1ba8377205e22ec18f555d8366304aaadc5730ada1492aacc5a722a1555e2c285252aab15bc2d855538c6601faaa8c3992a0e0fa2aa7c1d10396364aaa1d5430bd218cc3d0807f2a93391c6da81cb18ad550e2f385e30c5e17a431987a12a865524aa753f5802a4fd2aa7ca471d3e19745195549aa92120c0f7807f18ae399c6da8e472a9a0602896c39b2259553621e81351cf240bc6bf5549aa922d0459d954b8cb63a7aaa4ca3f148e196c27184f31d05551e2c2912eaa8b197c58a55438f3a178ca9f8a4aaa83161c7f285b0aa7f0e7c3e0553d8b16055aa9dc5851d9954e690788c991921a12a9bd35f1fda0582a9ad1351fda49a2a13d42707b554ce13d93ae91cf239c98d5531871609ec32e917d275d54be33b8cba87ab09ec1ea552d873e4c2a3ebc3cd0fad54ae306842caa5318b423355278cd64302a8ec3c122b550ee1c2943aa94b030c8a04fb983b63ee48c64cb5871e05225edcbdb19694a4e39c929291df013c47753cf87525292961c3b9258544de1df9136a44f0e8c91351c98b124722044d3cf0111460e1c59182a2430eec89051c58776471289cc3c122714a0e1c99282920f0ed44835307874603dc98382e2a9ab0e24a8e4d879b0e4db293ec7730a9d39861d8927c9cbf39847408e5f1879534616e8f4305b5330ea688cc319ea08dc66554d1a9aa371ea688dc6aa4b0e543db55238726052aa90c1d303a20714603432386ea0c8a97bc38b25ed547e30b878caa3b4ddc0a54dc5984206d46e2551b8be21052a8ccf110579545e1d99268aa2b01947df5509aa12293275fd14d210e0dfc75f4f9f87663e7aa89c2bd14a954460098009015d4aee25992baaa1f28ec1a88a48aa1b3cf42a74ddf839e06d46ef54fd9cc230f4a7e8c50aa1753c462881bd1829542613b8a66aa0f0dec1ba82dcaa0b006c00680b2aa07036c08355018362071c60954ff82e653faa7dc5970f8d4abe1d192ae9b1f361c6c740fb8a0203ea9b1c073027d303e9b18c0e9cc353ec730843d1cdd53fe0bb8224a9fb10ec62154fb8886112472c4d8f9bee308c0e58d8ea7270e2c9c954f99eae10347b885f105c153de61081bf1b8953d62f285e905b953cea6c8aaca9e306ec0ea8de4a9df179c20954ed9d8e4ebaa75c3b5271953a63ab8d7c9113222443454e78fd61e62a72c3a50e7a1f1a9b1d36329ca06f40e98c10a9cb4d8c60b81b91865488e2de9222a9c7)) (q (ReplayFast.packedGroup 6 0x15b4329451f8efa147aaddc77b2b4d452e26f914a96572cac52c8a610cb62992adcc2631f5e09729dcd5b5277156de2e795910c12119aadac013001202c2ad9d3ab26bd48de91b8160a3370a8c8cd55b18b0a100c79585730a4d56be2bd882eaa4f07aca9355ad8cc63bb2a1ed43d250a2182ad5cec71ef13e861368fa0ab531dec3ba85cea2fb0ed41a8915b0fde553a776c38b22fa0f62023ceed008e49a2383c3810e0e1f0a34ac5a90d293bce1c48ef32a9d488629492210a49569e2d587d4ab4b0e142c19442a797165c7c291f72b324f2aad1c351242d4eb69d681609dcf202447a935f1dce1edaad0c3a50f8552962d485890fb2565c3ed5377a94a3de29b8c38906a21ade9bb93288a2715f407a8512834304649b84047913a205a012c025036a011c35b81a0ab3f182c38585ceab3b16a406748d189be2342acdc5c106ae0a8c2e185b9251d56661d4922d279e1f1433685ceab2f18443e28647021156563b6812eab27018c21755918c8e184c2e7558f8c6a1e92ac6c38b04fa537aac5c407015212daac4ced91ddd41662d39058ab0f1e248388782a9c300f495d84150be21f1a046c649011a1202008c01129c14c1e0089306a583004496054e58022539296cc01125b10aee00882ba81ef004407b53fd80224ff2a41c0112905043e008810ea78700449e152ad80224ab2a0dc01128353b7e0088edea11f004484752df80224b7a3bec0110ef90226008808885d300441745277802249da7d7c0111f5d46660089198a51f00449474829802220a242fc01110bd40e60089038a41b004490652038022480a339c0110ce51cf6008873c9e6f004479b51658022459246cc01111b13e1e0088f86913f004444f4109802204222e7c0110b9d008600880209c1f087c70755859e9a170424045218dd61482ac1c5ab0ed61f52ac0d58119ea131473955818986131c671557f86ae3d7a7e3c0391f8d55f601b840ea063035c81854eb8e2253aa967c337259d55ee307932aaaf31afc91d54cba996218aabbc58329a93e6e01b8f9aa28f16e43c14bb5976a451c5c151ad868655827ebc0ef028d2cde1cb809d23590a060e481f70501018631f860b00c218ea101c17d04052c7e58f834b06862cda58fcb1906a22c7a248c00d1fad122eabb84911926122c6464491891e124472e55779d06325c2468e629d8744dc7618f78a6af0e149ab55758b521f52aa7c3891de94e061e587daa63f1a5c7504c278786309a6e3c3551ebd364e6e38cce986b0f141428640984f0d5485e4c09984e364c6d081d11811309e6138c35038e37ea613d54f038a309a6e9c3c124d1370698f81b5039e37b23fdc7fb1b8207140e481b11ba537066e081b327013ee61df8fb8aae70e4c9945501838a36b26e2cdad2a0237126c6c3e717fd305e0e381b10392305a6c2cd851b1a06ec6014dc19b8206dc6fc557189ee03bc2428858a57b4af4a8b50938732424a0decdb9037a362aa55d4ab239d55be1d99532a5634ac41f44e699cd230faab6c39303f6052aab5c1191afd55a61428faa9a1304dc68455658716471aa08c38506865042ab0d5171d8e485aa8cc3992a3151c6a388862aaa70a8c9e450fda65203bc87e554d87521f12655c0c31955552634884ceaa870ef4a9a551986b60fa2a83c35507e550de076813ca1ff137c23a90fea28b19dc7c24d1d820a14b268dc3a92289328668e8d1b098a3282289d41322c2144aa18c141100621941eb5385aa2e04649d6535786860f5a99cc26d236b076c06191b4a34b137c8d253378cf24762944c67925114c2676c9216a53b168c27b929d2a2d4b361d58156a1270d5484952cb87164b8a8efc39923bd478614d83330eae0cf28c0c38b230135ee29b8d7a9de73bcc0a451df85460d5416f4eef87164c726f0c2a306aa0f0c18f4dbd8c6a1bea663c1110e9e1552499cee106c900466de80111dde24ca660ccc7099a130c6604cc79bc2131466351b7a50e05a28d1c589231f16a42d84f23850a3c8a8b4c5a70a9d3c2e7859264a2631d2c3d74de5839206c46f2427f8b4e1542015c1f704fe00aa7d5c3c51f5520862c4832f8b4e16c213fc82104fd0046008832ea1db07dc64b43f58b5615d21f9c39927050cbe1f983f5065d431e2d685749d6b3ad49af4011886e004200cd5192421004600c801100f1430e0b781710fc52cd61cc8b34a14309d47ae50958b06442491d504991aa1b4281ed33924753f5638892f49b7b16bc6de4fa3901622742884ef5876a0f5a777c3f307ea11a400c801100ed3b561cb880911ea4c848434eb59e2248ea71bc71101ca4bd26ffc093260936f62d68eee9a1f1e8c3a24cdd80624b3263ec4650dde18fa183c307207931ee2dc85c10d11303629391690a512ef62c494369667185c4594b2796660cdc5934ba3872e3bd491d4b9388ae3c225c8c7390f5d2e3e02e90989713017484a4b7989ee42dc7764b77807e431a0cfc16d033d10062ea844908012dce7bb90ea90e716948db455f8106157a2edc54b09d62112274c48b0bb621cc2744b5189de02d464d4b4383f231ea5a0c5f12a752cfe13b8a3c966b0d6c9974b2b96562bec3318ad29657197c32e8ad685970b2c8764b2594c2291c13b8ab496130ecc1c2829b07a608ec4304b058b4a0efc7bc869d10364e624eac37f286126f607793ab2651) (q (ReplayFast.packedGroup 6 0x218a4f5c90f2b8e0f241e6892312aa435c4f54a09879a0e02502c3b5174527960ba921712ba218c4f28a1111ea15fca43496982f205cc3da94870e2215fc16e818312d125764ae9216940348f411c91ce93e7177c01249ef8766519c94d49eb9356253235ac2750d6a47424efc32d0536523238dc17502ee1c6a4ddc175002e05cc413936c934b16242d8493f90265732058c2d506bd007e007801d04d2269400f893f016126e61e48328935b1b7c376826093571f2c0c149a982ea05dcadf49a582ee05cc13489a5003e0ea411149a582ee05cc1cf82230021233e34b84df119d1b4e36991ce933f409c4cf494987c23c1238dc3cd12911c4e0ba81731b1916de38d87130b6d26860bc817307420b6a4cec7111289266e8eb85b093170e844c54997813a32124c8c17902e6408a4c7c4f70a25262e0bc817305ba38dc16d49898b5249d24c1c5a923d5257643088131d8225724c0cca106da45ba4bed38b07ad25de08b93748d6f0e2435b495da47a4f4c8e7495b900e48424accc571afe04c469f49498d52097a4a2c0e52a7523b608b89bc90bb1e5447683da8b9b13bc37d42b5874654f20f8c597259906c6978954e803f24a448a827b1291004600f801106b6003c00b807713d6244a00fc2b5078e25542e682b5078e0f0c2e3878510ba0f141d68175002e007c09381f10b4a06c44bb897d0eaa045c6a88235046e46e20d8c17502e625143aa81171a9206c46a84945931209ac4cb41f182ea25140f88755132e065c08b8d4a928b25f43aa81f1822e3562008c011056a0f1c4aa401180220ad41e281f110ba2454489817502e609ac0cb8d8302fa247242ec2b50786248a0f8c98107860f144c8898f002e007c093811703e220e640a93ea83e30f0c1e2899106620a6c1c683ad10921f8c0f883df1aa914b634e80c323750e763488d93047208dc664401183061c445de82b5078a0f0c1e395c512b6004432a83c707860f1442e839d0e2e26b42d29119120a23d491d816712b90e7642e839513520e7450740118b9a0f1c1e185c70f0a0f1400889590a5a0e5442e865d1d66260c4d48a0f132e0a6c2d28fb88a5b28444d589bb1072266a008c3c707860f141d6852d002121764dc8717133914b62e585c709de1ae437b439d932e076c1d6871705362174486913713dd0046296839d134a1c442e585c70b7e1734008912f128a28444d589bb133628141c685a503b6448434e89f2928b17342e3878512d2198c7598983141e26e43af8a008a5b16144d2439d934a1c441ce84ed0806251425e85730a5a053c504439d8b9a171c3c2895b072a25a42bf86631d66260c4d489b9132e0a6c0ed839c93071c5c4d68755133925a64ef89a092b7284450689ab1376266c1c685a503b647124a2c4ed25650e7642b93a4856b05dc0bc82b5073e0e0215ac9451e0a25a41cc82b50306262215ac98b073216fc2e6878f2b861d141cc8983073a256c0b992f51cae36fc07282b492d325a478249df8e2e277a4b4c39d12d2282c0b98bcf168632145e7c17303fa07ec6cb4a0b801e007405749fd98fe2f3c0da8c76934b269450689ab0e3227f2504c00f003e163420184b50ae634724f5c17502e6363a4d2c9eb134a1c544d4496992d23c12313c4450c4d27ee6d08dfb03ee32224f5c7170e3a27ea4b4c39d073225a24d3d4010f7525a64878951123a160ca00923a92b3269c5048717141524fe34183a929fd0bae1a18f02830705dc0bc893f03060f941f08380830724740c1893f02ce0bac1ef894587c63c12175c01f001e041400b8077128a25a44ac89eb05d52516007801700ee03b448982eb82ea05cc1a38d851a2606c46884183803e003c49f8167020a0bac48e818302ce25444a2890f0b0654d41e083b912aa565449152c78b0654d27acc4f1258d060e2c285a709fa060c2d88f590a4d24feaea893f2bae169c7b381830b6213f42d385cb0b8e005c00e8f4d09d6440a0c1c5a7002e007c8a8818320b13d662e380171eb13f560768fd4abb706240a78f90abaf2474aeb8928abb31d7ca2d55d785d625441c891ad12895756175891d125234944a855cb876a3282692c3b31943572c8c94bed8b0a16c24f5c0ef01e22572497c92f13d634bc2238d2493d710f42208d26925f2fb45f5843917dd0bae17591f91f0a47dc1d5891d0b12003c00f810b02ce055c95d893f12520e142c48017003a57542d885a7019224bc8d689ea925f005c2e38f2f068603c40078ca10f464adc03c8e5f125d575604986550b96007426d85ad095e12042ba84f5126e24ec2bc84750b46432a09cc34702710bae0bb817902d20e7c1c083c307be0bac49155d389d616c2ae8c4f10b6146162c4927509de19dc8c255cf84fa3aea6d9cdb31b51573608893eaa69747dc5de816885d70bac00f8017024e4d2aa21c38f2885572e47f946190d64d5a680c5ab28c10bae00f8017024e007c00795c9020a05d40bb81792b960e041d68331066e267c1e283c7131e26b408b85a52646340440d82eb07c2242c68182370fa1572e0998d7eab93003c00f817902e60b7416d8739020d4a261439288ab8f0eac78248f790c2156c47b55c59312570e4c1871713153b2676483daab830dd418f55bf8792099aa2dc29b28b556f6196916c8adb19942b687db0ad215c43e283790ca515b61ba837d0f8a) (ReplayFast.packedGroup 6 0x196c84a4fa987d60fc438a857b1f524992891c757077204847be45398a7222aca8e512181de144288dc59f20e222b440e8dd2a20b059c4b650df87963362440c3eb07e20fbc38a9123110141c61f883ed023214ea824c4eb127140e62d180c307da0fbc26d84d1112620747bc503192a6523c4a0451787323ec228ac5150aba145a811c2f3004937960a7948b021506f66f281bca02f4fa439f92d29fd30a8c86f82e29faf09f41ed4fb983c60ddc15482251a9600ec0104faba26a4ceca2d4f8787de0fc441745398aba156c3a985388b1b163497a8ed301ca23f499a88969e6f19ac0284f078c6a13b42384b7b86620cdc5bd4f058b121f1a3c5c0392896041a1eac58907aa1e2c3ee840c8f1716241ea87c50f7e0dd41d285f10f16439a1eac4ab268107d61c383d483e70dbc0fa81f31e074ba40a54efd86b6523c0404edf9bd60bcc6bf4ecf807e50aa63ec37b1e0d2c2e82488fa802f196c00b4b07960e03b40788b0a960f2c1c0778b7e823b182c08e80b718f936862f5864900a1174e2e98720801f003c6d04d59801e356238dc00f0e35147e007851e9cd3003cac84e57801e56a2726c00f2b6d37b600795969bb3003cacc4dc1801e4f2a66cc00f294930fe007959a9667003c5994a0d801e4c1a4f7c00f29c927960078cd88577003c15d40f7801e03da4ddc00f27f926ae0079482821f003c08745c5801e17124d4c00f13c9268600792ac9323003ca0d477d801e1df24aac00f26210ba600782e892a3003c93b494d801e46624a4c00f141920a6007882890bf003c42f493b801e40e2494c00f2419248e00792028ce7003c339473d801e1cf2489c00f1e6d22ce0079164913f003c45945cf801e3e1a0b9c00f113d0426007810880a3003c2e74021801e0082021c0511fd1007e02190ce80231a748da400f801e248c00881ef02e6244c00f89ba9247248c489801f04ee24a2491c00f1c3124562d38f2e82ef0efc7674173801e05dc0b9901700211c4ead58f5c8d533e347638eb68b97368c61b81b51ba9171e1c289ee8b7f0274979921087c330fc7348e8f0892313a15bc3af2a61060e15b8dd91b4a06d461d4175836637b200ece4d1bb206dc6d240178afe3bb2007c17503060f841348017003a003c1c5895512764e4c1da85a110c23b043e78691019226a49678922864f169c93a400f87c2003c144892882eb0f84007817702ea1aa41e68267002e00740644183864e2542007c913001e05cc6da400f801e05d46f5400f87c21c4c2e385bf02ea003c00b8173036606d40db85cb0792245403b8dc10c721e8c80781831322317c79c8bfd05e6248a48ac5c70b7e005c7268c3b0c72404c4d081828b970f84389800f002e01dc2e585c70b7e05d40b98dc10c723b7c0c14713852e171c2df800f002e0f9c1f2816700ee245431c8713122524de75b811725d924662c295d0922b57240c143e187c20c9c1348951125224647ae8861102624521f0c3e107ca3c1248ec3a120e124567bc893a921f169ca0743279226243c2c4832702ea003c00b8173122a1f14375807717fd2456489890f129224a44d5894d069e395a487c3271226003c0b9801d07ca0ea41d283ab12520a5c48a80af123a243c1a0817d18f202748c28936864f0cac1f383272b8e26ac72b916b06c60f241464e57929a24a41348297052a0ea478283db07920f34430892322fe255271bd09f1bf700fc2954dc787164b3a6dfcf252a1936861cf810e9b27459c8ed87d49b1b1be432386fa917f0ed48af827d117d001e0258083000d361615480e29b0701a48294b778bea2dda0a2c5710ade3e440a281889ab3163c3988cbb0ce219943e187a506ee18a47da85ce9aab02dca0a4d518afe11d42b34d4b850e3c026a4c4eb2711262e1a58717220a262a68ec3ab29f518f62d485850c7a574431c412d801a00240964d13872a09eca5e87b891ef0ecca9988f72a6134461e4837f055656e24f2c35713c9267e136899e8b2b1654ac54977877225da687c385235933f62be8fd6966f160459b4cc98bca343a4eac37b13a921de137887699431614197417982f2567a644c033208d32161cd936898ff0f0c6e34c77807240c2017c5e1005d12a61be92de811b12a40464bcf8cde4a9a167c2cf02a20202508c38d28dd0bbe1db82ee941f0edc95a430187920c0217bc3b705ed171630c85c482ab0da40aa4a0d87924a3a4f5c39f239127961e493c2933f0ec48f7498b871a51e2436c38510d925fe1dc947e92f30cfc88d496987724c9238dc5ab2b521f62387c2ab0e1d1ac61d58efd0d0602b496b90db25191a16a11886087a30f1c132439d86d21f02063c1e32541007e48a85cb0b8e05d4134801f07a20e6ca7f871b0d0a19e43588919018e09a41ce94d319f91a160b386848e3705dc0bc83c707011a164a8826902ee05cc1cd8223012653fc32a9305121d0f4600f8929123209c4489401f922a05d40bb801702e609a400f839b1f563ecc111401f925224540bb817304d2279419583d1003e27ac81383a729fe088c32a80ad12a225a447985cb0b7e1a1438d832b069a0cdc4bf942312f1007e4f2832b079e050c00f899f131625424cfc3cf0686267a00fc17307524a2400f49e5a05209a42e585bf13d6409c1d394ff02ee05cc11180ad0d0a1c6c32a89e507162542505c57f25ee))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc43e8899120a143c288927b000a4a224cac9ff132a3e8c4ba499593fe15e442d89d707d60fc41f78987142627dc8bf84dd10b2220c44c84950a1e1444049871d01ca0ad44d7498787d60fc41f791f70e22143c44c917f10b125ee3529574912322444a3497392823ea44a949718b16169c8fb8f850bd6199472b95750d4a248c39e8f95011a120484b81f092cf00044a549658b4a2162423c40d268217c43df444fa16e14421c1c85b13a2274c8b58986800b1e44098844e80030e0c2bc894112ce16944b98847090600048fc885b10d20fac1f6893112e2253c2d384fd0c4200121c1c3eb12ce0fbc1f885a510b2220c4b284930caa3e1c48291cf136a21844b988470b120ecc1ec83830f8925ce1f883ef2331211e4b383b3108e27d24b3c96512ce254c4b98965204e0ecc4ca895723ee1c444bd83eb07da1884226887f11d60d443cd4995a04e0eac4b283b310b60fac1f687cb23f247dc3918f8523f617ac32a8e5b1cd22654aba9583227526561f583ef135e27fc2bc849328c2222a4bdc3ab221227c404f899892e725944b390270766216c4eb89d3075644244ca809f139d259e1f583ef22c1259642d88689123167c8388f7b2a2d21a62718930908f0fb41f784df0b4222448af47f989be133a1eac3eb07de44ba04fc0c31e8d000e3f6954923c500064e6885b0002000c4b9809f12ea468c35d84f2813f1aec4b34005889a4a1443e4003800a027c8bf8002813f1aec42d84f32345001690680038b020e241d983f107de211c42c928910d2201c90b8133029100061d989cd000a000c00083f107de278c4b28389136627641ea89e7108e2164417890b10d2201c40a918d232255bc0a581630ff2027a1eac97b10b60fac8d183d51ccd25ee1c4897b13b3168c4ec497b876625ea4d9c3890766156c2be89db12f725ec1ec886110263b041d9816102222774a8b8f8d0b4e3f7c8f7877f136525ee13e897aa2130f3466c49cda2de0e2c42d83eb07de27344b18965238e196c2719108939b216c8c1865b071627344ec83b307e20fb41f785a309c2211c4178869111e0f6436084cea3070fc41f791830b46273c4ec83eb07de138c84a5161871615fc8b0486d823621b2289c7190a253e8e1f583f10afa03bc7d193728fe321ac3f891a707a5458632d9109238d37fe2c585b08b1b100c2c68711252e556c32a8dff1f2141ae19c94cca093221c24d5039a2c24ca24d1c92b02e6255a42dc85b07da0fbc4d191a309b613ac49c893d0b4640e448d83cd23ca336434883ab0752133c4888917268a223a818c3ab19b13d1e1f683ef0b463d1c0b149a39346255a7ebc3511fad27860a181689347268c82489e098ef54448ff4a07aa5a4c2c1d5816893c3278449e49eda4ee49a24f4d269138a4dcc4b649dda4d227724f0c85b0b1216c42d38571134616941f883ef128e24e4801891713c224ac1c38f8312964c2c33b83ab074a4b9c488891f1282504c2be906a93c316941e0885b0f62059c4888119272a4a244a7857d2061268e42d8589134616c42d388819102251a4dbc58120d64842440c5a50782046444092890b0215e448891f91281268e278893d1346252a4dac3eb07de1b043638492934716941f683ef134525be44893f892cf16941f683ef12ce25bc4d1c4df2322224634b889092e3251c440c539129d216e44084eb1272220427884eb09b6254c42d896b8b4624f242dd1ad10b52206440897112a625ac2c285b10b52255a4b5c3f107de268c4b589f912da15ec93c880710b2168c4f6496b936a25ac2c191d6936b167c1f883ef2b5e47424d1c58b02ce16c42cc85a913fe281c4e5857b02320ecc9444971910225c408c894692e316941e087c91102254c9f59289103615dc2c1857f121616c42b78571136e26d44f4915b134646e44b2897112de100c7c88f071383017441349a38b4a4fac40b88a71102254c1e092890b0615fc2bb85b10ade15c44da89e913c2206c485915b02ce576c4d189c093d325b4aed89dc93c30fc41f6875f0a8526de1f68d7112a616941e092890aee16c42b8856f27d6206c485857f0b06220409589b5136e25b44b2915b080606247c88971210231da4dbc9b505ce4fac40d890b12a616941e092890afe22040b383c107d60fb472d840313ba27048ad89a39a1e278490189a2936b254c2d283c1251215ec4a048818b4e16c42c585870aee15ac650853112a626d444085a322fe259c4f489f1238a03bc19f81172b6522061f883ef10b2201c479888112d6276c1cb908726423a22440c3f107de21644039279110225c24dac5a712a60fc41f789b522fe21642b38807103a3e344db87730aa604449f589ff24f225d24dbc96124f226da4dac5a71f1e0f44132876b075a154c08892890b46270c4b389e9136a0cdc35b528987e20fbc2b3881d02c149de40b88a720e148362d189f48a730fb429c91d6a407489c94989b2a3df279c4ee890f2329476e1c59216a3af0fc41f7859f105e47464529070a3930d44a6651ad87e20fbc8d651c593da3e3c4da51bb8b0e574a8dcc9752322259a42dc3eb07e20fbc2bf88591106124c32d89c702ce216a8d6c94b127246662bf865b230545fe2d185a513ed216e42d916f8b0615fc4b2485b87e20fbc42d87ed127a0fb41f784cf0d223e044a5869712ad459632d923aa25f) (ReplayFast.packedGroup 6 0x4ebc776938d10c2198432c81f310263b0442b93eb0f9a1f3c06982f10e0217f415041e186aa07824b7cad129722aca4b6c35706b62a843548ab292d70f041d08a4512c62acc1c483d910c625ac57895cf15b925ae8b582871e1e2bd24b1c28527761ff61ad869386aa2bcc0f0d0d71541031613e8a44810b1ad453b81e30b4a0ecc0f794270d520f6c55088611dc20f244098ec1151a0e049f587cf27f20e1414c81150d26215c04280c50ffa07824abc3a712ae2bd49bc90df221247dc5788aa114ee3e1413a812b022e0cdc6b58b091ab62a3410f82d52a79255e1d9838b12ae2bccaca8aa1022e0cdc4af923692af255c546838b07660d44a66921715ce218c94a88f515a2471c578898314ee291413889618e262b724abc38b12c22bcc1a2921710c2218c409884911ea255a4b0c38b2b2a2a84196921710c2204c7c6895f8b462b724adcec110260e9c0568add1ef24fe453b8af10cf6352a4abc3a707221c5c78e8f990afe195456880ad25ae039456e82c31ef205ec53b81e3045525561ba90f292a72054482927b27d61d3c0888c2692970a2ca1f49479bda39a42a747bf8b5613f42c787bf0f8a1cec1ba871b24121f6a4a0c773184d24f631886fa9273163c2e787be8fbb1ce48ef476d8eda46c42b789391fa23f3c35286a112461f740284939855648ba498d049101924ae3b7876500a124962c787c30f7e0ddc33e866b0efa147c7da89a0922f0e24090859f246d244628182a691d71f6c1ba88ad92aa15d432487c486670a6c19994b08adb1a842b647c78cfe1f1a454c59d1dfd22660f381e522052246305888b90fa18e2444d5831f0a184c1d59583021e24a43238dc08153395c38d95a7079a184c35940a3814602a4010487d8bca178c68e4495a5aa125242dd55b096d16d632e8d128a730d0c8ed417783b605da1f8c3850e3221f41eb43ef9f0a47dc33285cf0d4a56ea1f6c59709fa1cfc080852885f31a94ac1415582aa0be21f5c3ab0b2e53840f88041199a10542f68d1c800b065c0864001800a16d40b383ed000225b488d8974800300042be896b07d60fc41f78859113244821f6c5b502ce0fb2226c1db222100060028001111227142cf85391396216c4df9071115222b443f881d24d23e341de89b1132656544c189c9138e11344e148898a72059c4ab83ed82e6254c00283ed128d2206142909287db1a543a7859f07e20fb41f781190a8622944178583122114e6002800107e20fb429c89c50b3a0f0408c896f24d114e61e085390b4a27b229cc539000a441229cc5b50a7200144448881223627e2444c0052236280a440d48f1102160c4a94881800a0fc41f785a5078220bc40a9269128d14e629c8005128d21a638a8b368b6b000449543d5a39e131c91e4005800224ac0b3800511120f542da891107d60fbc43490950cc6245c4ab824707822202434c58107e20fbc4ab895312964a1c8b585a50caa258c48b45b59f1e16d21eac889000a24442c083d509060fac1f883ef12a621a494385a50caa4322444c00510b622222dac85b0b6a22264ad89308b6b252c4c18925077222022d9c47b00a100162d3893920e6216c2d383eb0b6a16cc1f685af1cf2399c0028f3f095a127c2558deb193615d42a28e9f09fa151c753854b1dbe36d40fe802490d3000442d89391222268c43483d512a521f644485148003216c0008930800723d4404935f133a3b4a000c93d0002000c1f683ef0b4640a41a888911296222c31084e1089a255c43e887f111a23ac26787990d222612448c8910b0e000c1f584ef194225044b9930b0cee0eac1d287bf12be1c4407885150cae22844b0886b1f1e51244ab497392e6000a226c3eb07da1884270844c930b1d3caba49818b4e3f7a000c001127125be7bd853a929f1c8c414488b89c225ba001c003000224e493a85a7112100161f583ed1115000e4a5885b1262253c49e84e112de255caca8925075e216c498893d09c20fb41f788810b4600147c68957103216a4001497b8b4a1aa24b7c5a1000b0fb41f7896e80030004002894a92cf10b421785b90012104204fc4112a8d001600285a923d6216c04f49659ee24364a9e491b885a44ec4bd409f92620ecc49e891b09ba027a440c93d013e246a002c00512ad143e1c2943c892f16142d8856f0e6232ecaab90f90a51001600284970a1e32844404497892e259a4b1c09d2195247e2c094429117315c7338fdd1cf1125e26d850f000a0fac8b58f930b4a245c48f896323ee47e47c2894f0caa222c24b809303e2148c733488b911621aca24496387e20fbc4db89108a1f00144ab885b1262143c4adc4dd1279143e4ad888310c2143c1e783eb07de12540498169076a4abc9ab891e92b7143c1f883ef12c9143e2bf89528707185c7c540059282265400283830af20fc41f583ef0b4a216444c850f0e2214444178815100e0ed494483cf1f46045c4f480f112c2257c3b983570f510e0e2bc899507d60fc41f785a5130e216444c850f0a22120c42d83ed0706256c4b18f57081e10349a080090b723d347388c9103fa36a24b1c3eb1ccd256e072858b0706055c15a83a7130a263415c89808707120c42d83eb21b2399a002c94f0af22654000885b07e20fbc7d4800513a60e0c2d2898710b2256c4b14005932a15e41da83eb07e20fb41f785a510b2)) (q (ReplayFast.packedGroup 6 0x2acc159881310c207641ec42b3810a260c0f08a76854302144c18a770b060e5c2d4815b07360f1c7c0869505161a941f48add019a3de40618815101248d4994913515ce2a3448c835b030e291431e903700fe2f6205ec04b017a034a123c81303c33de456e40d3901223d406941d984e229120adc08514be07641238ab307660e1c0f08af507560a8486f910923ee3e145508a770caa076c136899f275e024c43081f110ae0bbc14d815b02562a3419b82d51ad50a860ec81e115ea0eac1238ab314be021486f9109154229dc13686a883c3297c1238ab3070e0ecc0ec80850b160784578827b2a661974a98886310ce15ec47a88d515ce1ed41508a770b52479434886d709b616c2150c1db133e284404992af151907861238ab303c2297a123c16703b3257c1598ab3076607645148a5f010a091c578827b2a6652e44318ad110120bc453b910923ca0e9435586ad151a504c57385cf124a0a82178ca5f048e2bc443b8adc848f0acc5598a5f010a2b7412383b304da53b47bc42b383b205cc04241d99452297c57a81d91566160c1d9953115e20786042824704da25820ecca2914be2bd42c1895f03b22a340f0948915e1078657a8a2903b22a34a228ae700322b440428add056629dc8f5856f03c2160c40388f326be5494072871120590ace1de8f79102a204c159947a83c32b744098f79048d0766514801915a202140ec81e115e23b8c32e88fd260a0f74049935f01ca3e043488add1e1a55cc2708ae72b622b0a0f0ca29010a2b740f08247930629da0f0c399072608bc1de81db1ef2030c0668815199e1f8c1f38299229907660428269035e204ca83814b9f1a2a82042caf7010a29dc7618adc81a700041cb858326be052c8e380d100521fda062c3c110263b04178885681130e64151914d12a5021657b808501a607640628089151a297c1d58a45292a05f46da40c581124de406241d98112091c52f85b7048e297c04483ab26322bcc0f081d8848f258c12340d395ee02140698a5f0112059c0ec45fd8316441c71b45b795e209ec07dc167156503165788167018a2aca069caf515ee021407d8a8d0722022413481671566034c0f183c107923d24522886106820f5a160c38b22321fbc3e040fb92c62acc1c58ee101a74b3c550408981122acc06980fb14bd034e0698af50112091e5598a4504fa45ac57840d394520224559838904d216941e0824714be078c0698a8d254a1f3c34882c11e1e501c1ba954f1e922182160c3c1102a218c91e83d701760cb413183c91541091e04481d9956603ee13b8a4481a70e242d283c107423c3c5228905102a218c3e693eb07ae1d3c088832b066a42cc5504089945209a40698af5011228a45468a4503b22bcc0768bbd0cb21c4452f80fb239a2bc4426952d07ba484456841d9873e50fc09c8aa0811328a40698af5073e0f14134808881a70f141348397048e297c0698a8d035e4d84550880515e60d64a1141af8b06201c479956d2475034e1e28269073202263fe83e8810b2bdc04480d303b22acc2db8af50756165c54681af1a362bc41a18084835f16941e08a8d070a0f644308ec10f9e1a443e68813247a02ec9f5811110c620c41608a5f07561d3c54685fd15e60d143aa8aa11b562914a4a81a7034a05f46d281af1b2d17f67c2867715a2297c32a83ab151a47e457383eb0bfa1bb4522949502fa080c6d6848d1b4d17f67ac8e0107fa2b0a2dbca8d156616941e0838507b2218476087cf0d22204c91e886311ea16dc1d3895b15a2471c2bf8af11dda0a1c32a942f0de516de546919315ce1644559838514be0af45688add1f06131c57884ef148a05f46d68f7521ea3f3444b41d982ce034a074c0f90311034e0448a8d15ee16941e0894314520e3c0698ab307b2218443188131d8220249f5923d0f9a1f3ca09804b0bfa2b9c0748af503b20b063498af083b316941e08ec10f9e1a448b58a5f29722b4433b930b2a4e13bc378837506f224e4307943481d300041c783d910c620242c1938d1dda421c9af8643010603a42db40d3945202245468af703b22bd42c482c115e2196452f80d315e603ee52f839f151a0d2c522949501f5196694383c503c60a143418f4915a2201ca5642c1945245ac144952d14be2b4405a899683b3091c52f86590b060f142d283c1051203b440291352a6e2bcc40381171e922a841bc943e81f705f4a2b83e71b49034e1cf838f291e47643e18ae70caa291438880f5282605f4406880b1066212c160820081132bdc2d283c101a60e8c2c5808915ea1f2c57990d715420f241518ee11fd60e0452f81d903d2059c559926b06a20e1c4308863284e3bfc91b8ec1106202ec34881110f9a1d3c6d581a7034a27bc39e80f70caa0b8c0bd93f6811316941e0816715664e4c1c592cf10c2218c55088131d8223d41e482a327d61f343e790f302221d3c348832b12da0ca457981a5299a2b9c95780fb01462b4415e91c714be2bc40f1828724fe0222150c6a9154107860f0932e81a72bdc514896b14be0e4c0698af505422bc43308ab30d273aec56e46618f962bcc7c98ae721ae4ca4550880912a50a860698af5074a25ac52f83c105424c2c4b740d392d6297c157894301a62acc150865995e23b8c4798ec123222b72150c399166a1a4c99740d38002160c1c985a50782) (ReplayFast.packedGroup 6 0x2b827d4cae115b62a74512833315113e8e0e78d969f333de457244bba2a612ea071c769029e038a7c4c779289d36e67ab9281044918de43e86369ad707540e38db897971a8438d46f38356459c30786f297871a6c5e5496f92de35aa5b6cbc316da1a745e54d139a2638427c3cf490c713dee1cd92b08e370f1c38d4f758c2636f2177c1a505de0e02781c1a71e05297e14281e30736297a177c2ab034e0bba7a4c4250c1615527a3c5691fc927fe7f989fe842716ac1094f0f88de11a42f38fa49e1b04d46b94f0783a6075c6104f038f020c9203cc4fd1e063b9403c4f03806e00cc29349ff93fe1aca772c05900ba4542748cf3f20ae0c926c2c769029e048c6c24e8d9fb256d47484a5f9e46297c11241bd837a3a3276fcfed1969396e72d85529b4f50b411449f793ee53dc0e88da69d7f3a2c3d74e91a896049a746cdcd1c3e06dc6cb4e8b88ce070423745f38f5a17cc3d74dd19b5a3a2c61881b51ba13a2e0e5955c9b171dbc05b863a838300dca8d4175803a05d40e081cd1b1539c62c98e4682eb05d46dc4e5ba18a153a71bc28503c60e6c8ab8f229c1b16e4842407b8b7a170c31d403583c64dbc03d80352661380685f85549bef38346f18e8b0d8a3a426f1c6c10d963a326e0d5b5201536f637c8d8d0d7136a647091309aaf34546fb81331aad369e0dc8c128be717cc4954b7583ce008423f8b749b4b24ac3d64d1b845217bc1114d139bc606ec6274d019f2a50625c6c1a5024a14ba5bdd45307012dd6010876901212d2e14d80ed28e92a364dd8a8c85f711d406182fa969313f48404b2988ce00dc2374af78df21bdc314894c95eb09c453f4af38e6e18bc3d74af1875e0ec45354ae79fb202e256ec6170c1611ba568ce572b4d2b0e27e854f00ce3f7a546c76b0f4a18d45464ab38e2a4e32550c77f06492a3627e85ab0ed63404ad38ee50a9d29de1d4856b0a061f0c4c987c494bf00ec7db49cd9f5a27345754a4594422b04a098a8494530e2c1c48a2e942752844fc47c787521cbc3e349b1936202940104a11a4b2289c0768a8a941329b47bc8aae940711bc23485e7082927fe0f3822893f3078c5044985876650ea1a0c341130a28da1a0c341066a2a024fbcc311ba206ec6fa49f5948228d41238a3e93e30d44a6049ed95ae3bbc54d49e38c0a178481149dd8cda434468e49cb93c6272c4ee8b8c93d349143ed49e39396278a4f3c125024600824f1c35106862dd24eec34b16e1276e1a7827107b5276615685c310e9275e53e8ec315c5274e9ab8a8093a30e9c1c0930103c61ae24e7c56b2161273657f871d1521272e19f8b7a93930a8c19449c78d0219bc02849b19362008210ad1550429271623e8912938750ac852846c937f1e9416a87ac937318b43198050936f140c2a949b5a14a42d429249b3ab0a15d24d8c8d91b6d26be79f90e50c81268e01981f0933f042c01080a103e126760f3822a9333006c2829102932f002c08581f0932b031c358476981421da24c9c67f0e91263615494648f0b12042e485c10f090bd60cb82f4930f109c2344985865a28e24bac3071eca20a412f42fd8efa0bf24b9c0150012042a4b7c1311a4525b641486f692d7069c4dc4963a5924dca4b0c4eb080611a23cdc7190f35257e34891b492b736ac0d3908e92af06946d543f1868603c41f842e9a79e0ba23ebc3891e051da605380208ec74f3c6ec922d13421da43eb45018ec62682074c50101d1252e33f866d00a1250e34d914a823b2ca45a48755169501863d487af023a018249bd5b51f6522c63f288b08977202475f4215a14a12ea105c20b042a0e020aac3b3066e045c0ae8819102e204c41d885510c20552465c3b3126d22be03f8bfe8e43168477f45d98bb21c8446588ae800f0f340f192d7015a0e9c003822b0b7a4b14492c03f03210b2e0b48007874e02b496b8381059608aa000c001000d1fa600087e88fbf00043ef48b1800222c2457c001115d1f9600087e491fb13c48c74897a0aa04a22dbc28b0b6d21362d187e2901f0e6c4a547fd8af61c74a3b47f785164e0a3f7c4f11b791f8e1dc81170f6b03bca9b47018b0e13ac8c746db8cf602b498146ad88ce185c95b469388063c1a063c287018d03ee14280fa8cc34b14ac34659866e4afa31ec2a3229902261aa80888b6f19ec7c443dd8c461b6a178cc272a2a31fa177c94d1f710ae63b495748463205440b87e310aa08c2123c5a3048d0ace1d48cd8854303b48e642478d36030c7bc8f452295078623a8f7901861a748a041d9a8fa3e320adc3b504ea203c8c6414b86ca0c9207dc35b277502160a580fb02b602140b989571565052e514814b15660e241d9815b01f60ea4042916b22122bc453b827507b2091c430414b810a05cc07dc95f15ea056c042814b12ae03ea0a5c15b1452052c55983b303b22bc40f08a7705660a8456e42b3872e2054409880911ea21849af90871da648ec1ec83d70572024c32a8269215a2a32150c15b076607bc4a1816302c202fc06080d310c6563452241e184ea25820a5ca2902b602141cd81e114ee0a14787881502963e345798aa1100a424c54641e183b22bc45148397045e078440a880911ea4d7c8439329238e03940498ae715a256c45228add019a2b0c03f80c300e62fa20a5d595029507665148397010a260c53b83bd0542))) (q (q (ReplayFast.packedGroup 6 0x3c5e968951a9d2f019c0944e85a1c240443a54d1d8bd647cc3464cf59ce6385c74b8cf511de3a12500c61100a104b6096874693bf00240824911a8be4c8a458d34125651cee33f873b1a39224e7bc827525c921f62ce922e907f0f043a981a08fff241440a8a008fe74a9c7a647d786ee5702102c393040919ae991940513bd07862d281e0877f03b409e866b246909161df82448efb0d5415194f50c724d943058c7e8dff21f47d243f589fa0fd2342c4fd244119ae3f987fe8b2f1c6407a94131e4247321b5c117067e26f20efc1eb1e2d077639589108337058440988612a650666335867d0ef900ee1d58597235600ea0b2c68507ad03462c087d6800316941c483b52a9e3bfc43186972186000204dcf870c7d00062d283890b020ed4aa794d521023bcc430809b01a2204c000816281ab09cc34d84df08ea196c2bf85a3077a452c888888f11260dac0ee81df110a23d4417881d107e46948ba939f02ca090c01685dd0dfe03540cc819b11613bc69008f68866b521c13e83351de1478e26f9174928715544e78e690f891d8e061894285d30f343b1856923c61f6435582e8a35313f48d44857872e1c74a098f11273d144e1d487bf0cda0aea0b8c4f70a2505be0b7817110ad4c1e34b94aa9e170ed4785915aa3db166c8f64cd9874a3362137c4df0b4609ba97ac28b03c60f141cd8975126e0c02979c655250d0dce1b98f78a5e30eec2d084cf278a1f4420b80850e9e153a976c5a521ea4a12974c5850a514836906929aa5bf18bc33a86fa9dcf0e5c77342a78ece0a8c1535189903a3542153c727054e46249f89502a5ab1df409752d38e56248a956d2ad08594b369a08f6d0df525c627b912522b50ae635282b887df0fbc4b852c98ebe56f271bc49d24ba38da0ffc09d03fe4842949c57f2525442e2c0865f013a484488591a4a57f0a8c17142c9977a4a1c2f5839f0b120f1414281e3190a51943838167059256e449b8e37a57238da95ac26d00214ace422822aa5630d947d88362a55b564c9534f779eee267a4c6c1e307922632953c613254b3cfc1304e2b88e218342344c8b9c56322c2468e40a54317a417152978656476a949c26d076256b2948c1110efe2602947c7112741265e1d389f88adb1dcc9f5841f8222260217ecf850ce24de42cb856d07560f2c20f82fd132d4a2608c9235a46a44d28a4d14922691fce2ae87f28a3f4744042441f8ada41542dc86a50a3d107620e841f11614a061de9496a4ef3bfc939c697159949ae2c7873f27e548de07287dc8e674c543994eeb9dd6201a8a4c0ed06964eaa31ec3570c79121e1a1838507a5113e8a48cfd091a121c2274eeb91463baa8a4c8072292202a002c81710aa001291ac0ed2755434e1cb866303b608123fbc39b0fed420e07b8156932f147c35290d30576248c7b29083132e07b2917c11b0ebe3baa912c321055204a28a4c89d2ae11cce1d2873322920d5c151939ca41b206c48593c485fb15b417e86710f892c568248b14a40744d454951ef86aa424280bc2a30202405c95751d7944e484452e51d1825655aa890c1191ae935660e38db485eb0edc17a4b8d8c22198258fc1e91f6112267a9810a85eb0cec17a438d89121442101c2bd145d07ce1c68279068e05f40f9820101260dc489041f384f2080a0d7ccbb1ab219c4332885e818b0ed4091838b24e603140f9923a824721840d793ae81fb1dcc1e483a306ae2c24151935b163e2e347f58051024626a49d180fd00420b740f482d6a38b1a5c7e94659876619628dcc3872b4546b69948acea353163c90787bea34f15343d2436f8cbe09ec1b7510d813a44328ccc387070a29428c9c69104250dbe1c394b906de08128c6c5ed0be254fa8c1c503245d45fe7c78aa6a2df0ed4a995161a3222a728a9d51315713ec61e48fb0a263069c1b050c98d4e4322890d45103e12c7e1ab90b28e9b2c7c1a3874c80fb09e403e43dd84f20f7268dc117077209024bac1e31a3625d278cc2991e31446e9d8802084df09bc0ed83bd08ea1a6c8d44833822e0cfc9d64205a42202741024207872a198c908809d100e20349aa88571066081a88cc33b0009441e3a7910586b24e5a881c88d08ea133c20b854f21eb13d442c496f92de30ea872c065024d19463288480a1970f9c0c150c98c561be285fc34b286d42de515921114c142c6512921114b542b69128a18a12b28c404e8a66a10b1a5c53c46518ca20e0253bc4fd14ed245e1dc8916a02f0e9480b4d8b9b1618fa6f1c6cd1bc52d2e1c78b4a85af0b5c99e45178786145a7c1c3871f0535262018d48a0e30eec83843138626526a7eec4571fb930fe14293ba96130f2461f4627865a2c222eac5d50c4d25f61c4897c9c9b191c7265081876648da507c33b141d41c608d95d8951b2a34ac1424181da54da11fc241098e08fa82ac3a50e7a1f0a546c2f90d422a32824c27d252140b606880009eaf044c0004dfb9eae37ea25dc3a10975408e1389290a0170ec413693ae9f430e1c7d04fe58d3229c211bcadf14e61a64572410d846e04327e8cacd0cc6296a0c9d35b0e6e014201dc193007e00ec0f849a38062268a177c1e305dd3f3e50c8ec314493f365348ec315113ee653f80c315c904e609c8a4a897723d425d4fb7946a1a745204f999f3229fa7daca7b01862b827d6ca7b1ef2) (ReplayFast.packedGroup 6 0x35ca46bcea111ae3a9a776c77f26d5171e2d185c6930f100c79980d71e724d4c4c34dcd9b9a242a227c0ef0afa13dc2cf844e9b9b206c6e94cbd8952098a4fec1a1008e1e4ca594335903616949cc428f8bc641420d5d4c706762a5a06ad5950c5a18cc28081ab0e0218d4147833502ce035451a8a7114fa29e45358a6d0afe196c13e83b91dd90cd614795950c5a18cc28081ab0e0218d419a4921871609c41a69432907b0e2481a9372866b1404aca833501ab20f406a8a47048e290206ad595107a03540cb89fd052a2bc46e640d592422a9c55180d515390cd62809595146a29c453e8a79143229ac2bf83970cb60ee465e833514d932f62808a7d14e229e432d959514d63e0434a83d120a21e84042812105ca0cec6b24af184e609c455a49fdab2a3e0434a83d10d221e848518084907b033451f8a9b15a62b340cb82730d36030c65e8243052a20f41e8881b25860212147d5950c5a18cc28081ab0e0218d43e58dd902e6468c7b1828f016a06342328b0f231a46641a08af107a621844318813101207fc4fe90b11ef242b453850b1a1622b320ffca37142a28fc51981ff1469428e172811b0676459a7b1c5a91bb247dc8d0879d0fa914062808c789bb316246ec4c79879a439a280c50123c927ee2f4863883f70dd485141f984d227ec0fc81fb18f114d67b1816088f3399c9a08e9e810f16741da8583024600644098ec127d648f493d91cf0eb614d442c8087099611e2449c3b30712224a86cc4ad21b13e2e7c592a491b30e9c46c87690445369e36e8da6a53f4a7c028538b882e15429c4cac915c62bb456b83fd083239629c1c57b2a611d9ea7e8bff16611c3e3b3870e9b6f1d4c1e091bc978f2f1c6db452d94b614b4529537995622bb40b98aeea6ef4fe456d53759026374a9b6c69715b53c8e9ca8ab6932b02b44ca86831e450bbe0f183c91eca20a414383c905de19029b5c9e70aa5057e55395651535030608a80c102bd4da613a8712817b444405e536184f6297271bc1e3050a38da9acc0c314494d16515880515f14cf64118cf6a653030c54451e7944a030c50c49c58ce613b425c47f186861fc2349c3a71a9503a627691e6814718d42768693080603a4233805d01463e444e2941c9b6f36dc58051e78c6a100c3569396a39b473453e518d955e295450f8aad22162ad27a2c62d0f59389602c812883ff076c90881ff100e05f44098f7914811906143864091473894536476384ca0dec15683750ed6560c4a189cf0e5e1f0a2f9c6a30be505661cb811909ee03bc9949537100e204c45191ed02b24852191c3770645171e3b18f4522b10cb620492b684634a6c09083850b8e0cb414d8230889b11d422651838aca133a874d0e90a49426e84d8ba6817b09d405e48b1a1b222c23cdc34b0f35453e1e4914e8efb0e643be41ff872607fa876c5a326ed125ea97849687df45141f74de58afa4daa6d8c59d23cd2d961d98b6499070e7c99742ad8eca460a070c0e1055908d60528234928f251c3e24231876e08c25a1cde501012ace2bd8ab291d723ac3ea434982fa0d246ce48cdaa5a463420647458e8a320c0fd8b428e8b36c48768e148d3f0394a9b46458bd61d1203ac449039e01d223cc6450d3e11e4466533b87aa21825b2c3c1077a2d9299ac09d14a50f564098ec107a9234ea7388d2a12b425456c51ab8c2e3fea103c1db040d421611b869d2109402e2dc91aa8ca712a43294955a23a294a31ec9550c793b1e763900a82b30564264853aa6631bb47c251d780be4f42330d2b904cd17162e281e90cc13c1e90c86f09c17475c5674c499e0e382c0e88c48a65709ec13c8a3a96134fb40f8494990520a8c1ab8b09129219cc25490c0a64b0f240d289c8a2f7069c4e44fa39e4a4cac30c85549d5f3ae43574e059be6307c0eb8e049cf704640424e6f8ea62cba4d4cb090e6e1c9c4d484a90ce620a48604d81888239ba6b5c56b22f5317e7f589a897fb317c622853717f935667578e7b0a6e36024b6c96d1c3130ae6158d6b26b130ae70f8fa31855306e60d94f1293a387a4b6cd5918ad24f627690c90ce624f44b653219ae614dc73653199c8e04cc69f53159afe39e429b8ea6a37f1d3c8df4e659cca14dc6b65311a10e548c532530b95d255cc51552e599ee39e42628e88a31346248ac52e1824253a23c6c5bd0b721e32684cd0917f1472e00491caa57b124484982db04164f22959c6912419080e9088202a54f3de47f6cfed24f148d67e78a30a45f19cc75c51f386ae51028e6c0c315c5426e7618bac9c4b030c55742f9a6b61dac17c95830d42064c028862f8c5e1e92703c0c315bd035606180d490ef295443b8aae92df4844538470d874a4c2a156c70d0559164e2c9896e8ff71fec84d8c0e9ab7356c70385371c490bd61b882f4a35718c49704eeb9dd64ca249ec4ed127945d621a87ac9b6f1d5c5544bc78ea61d7c5524bc38d5a1e92429cbc3178d08d60f28db684671d9ca14415d822e08c40ae82350466214a8b3cd6722ce3532472c3b32579238e76395168f2b1c5c3ca88e311ca228c47a93dca2b30ef48ac514b9ef2205440494169967070c65940bd87663d7443088631026058c05e8160a2230ecc2c195309ec702fc02580d28b6712f47b1840b0b65418e1bb90629f4b1604aa14f8780821042790c57f0b69)) (q (ReplayFast.packedGroup 6 0xd2c3a98167077e28aa247cbbd0e222ba40b3898f145506564a085a702e62bf42d2839f0b124764092819515f2523c57489a52826201c40993eb1f1a04445519015287e0d643b9852f054b1eb422c924e832b04940b98afd12fe2a8c0ca8ae9041f32845de872909fa169c2c491d90aea12846d0878120b21094279419586961e3c1c785a7177a16248ec85eb073e0abc28489bd21a21d249008111021226da092c1251546065457e848f21ae2be2092ca8f032a2bf40928ab512a620241aa82a3041e220453082a515f6059c935930a854b049455a8a8f041e2204530819515fa254c47a83550546123c57c8089273628ac9d38ae8841f049455a8a8f032a2bf40d88afb011225020d8c3c305460e642c491d92126083c1484125832a2bf41e085a5091e2be40928a2b0712291c1a781b121021d3c3a98111010a26049b88ae8824b2a3c0ca8afd0b4a123c57c858b0746435c1a89395154602144768afb024a0a94530838720aa421477f42a5951e123c57c819515fa435c5518ee10d3d04962c58a8f07461f8415282d502ae065457e848f15f24e5404290d715460d442d28111024a42046c2838714c10a9654787e1032a2bf42478af9272a021486b8aa307821694152811111cd23b60ca8afd091e2be49ca80850b4e0d441e094cd23b62ba443084fd2509239e3888351237a1d3c19290b3217215523f0ca8f0746162c3f087c315f5090e2d490030cda2b4c72b82fb15bd065649d8711091e2be454781951456162c0b383a3156a0d44121855d15f633648848f8521be0dec53c8aa32756205c409880310c204f47d080e514c2055c110836305b515761c591db21023c6c431424386a20ecc088811702322a8c042877f21be260457d94cd15d106560ca8243022e3e3c5514243927616a42478af9151e090c551833f20522ad40b98f7f0d2a3c6457d870314f20e5c4d088ed0e822ba20cac93b0e22123c57c8a8f010a04641218aa302560cfc3ab897722460654574855d156a1cfc4738afa84872a3c121835520522ad249dca8f12762ad40ca81111b8e04ac1aa82429b8f2a3c49d8ab502ce28ac0ca81110b662bec1cb848f15f23e3c5518adf07720cfc2d188ed2a6e2514574493b951e16cc57d87e18766123c57c8a8f071640a4515835125c653349d880848b671624ad0448f951e123caca83570b662bf40888119010a1dcc859869f94f23b0c56f448f95461a7c2478afd0fc2291a247c7cb15f6123c6e38ab48fc3123c55a87cb15f647c49d58a7910262184490469f8f962bec2478ab5071602142cf81190b66196455145b3891e2ad41ab82a4891f1f84088848f0d3e16cc57e808502564fac17891df0fba20540b3871115d2226c6f28a2a8fc3123c57e83c10b4a0d6c49d87e11283059c51547e18f962beca9b80e501de2ba439c82e10a561ea43d78d090bea118c3f0493b822e0464551894101091a7e3a78111091e2bf41e085a50f962bec2d980850256068457481670fba1a7c51545b3891e2bf49f5881510120f042d287cb15f6059c515953724f2039457485658e7254ea247c69505ca0652152c24315fa4fac4098861091e0a9457c448f84862bf49f5881310c216941a89081070e29847708a792046291a152c7cb15f6476c1a68a46848756541e58af919b22bec1218ab507160d449c29080848716a47bf9093048629e4126851684873e3c042859f0796336457d81671456160c1cb86950eee1d3c2d48f7f0c221a441cc82a3077a52dc3da95371efa205457480e50aca202447a91df2746421c388893b01261eec56f90ed09b6123c2d98ad2832b16a47bf8691078e0a9453c83bd1e322a8c7c782a306aa424c18f808504d2065493488191076381c1214f198d2a1d3c08b93ab102e215488c8a46854b059c515817315f60f1c2d48f7f0732291c56f85a3054a424c1f48aa306560ee408b93ab0fc654dc40a881715d203944048803210e024c9b18ac52b622b4c85190b6854b291c34a874f078e16a47bf839907ce094c12682a515460ee408b93ab0676205c78c8380a7634e8457453ab9f1a4e162d18adea69f310c71781bf1bb51e162a487850ae921a60778868a0333e0480c86948053196c0144ecb8f9647e40854b5f87663b2a58aca61269e1f2c5af8dd31026218458a534f94c202149a7939326ea218231ec3570546218431e8862a69f09f45194b5d96ba374c5ac52ab878254d26d8c6551dad22ae4558db0a2bb16941e092ab02c1189e08b8626a05b0d0c078938498bf0f141cc82a318be0b7264ec0b5013a32727a0c167143137c60778b368d0f16e43434d099a1235826a9cddd1aa614dc6f84eaf9e823aba595d28716553c6e2ad915c9daf0cc414d871d1e353ad62f385ed0df53aa632d8eb482c7010420a4029872e459475a930511e600a4409816f02c240b40b14de39c1a3b5a6c4cde31bee1b1c3678ea8980f36240dd8c0686ef0ddc9a753a58b4605829cec463006e104a9ccc033116913a622384e8a0ab0a8c1e48feb20aa45ee1e4878122f54e36151909307860d543c08321034e0a423dac59f02321ed29b5c74f18f1107e1e085a50006241440a927b02c21d3c20f52c3872e0e4450d52a5a56e109c23351e580ce0164235518d9442288c26e8a24a2cf0ed4abb50a383c6518c780503586960efa7b1ce6d21de) (q (ReplayFast.packedGroup 6 0x36742c4882122d61f2c34886bb1716125c80d8c6b087e4d2c391894f0f7a3ebc6f687ad162e059c77e8b0723662f3258bc43f0f9605a401d8b0f18022c5c59e8b1126722cc2635c07f1717365433b934b0e621c8c5c5892298d318a436e8929236d2f3691980b500fe2f346378c6921aa31aa477cd031a0e342c68288ef193d367636f8d959f0a46da6c8d49102d136065828a5a929f1cbc4a74d47879220840b493311f0a2c2449486df034e4f341304d43810a344627988208d030ae4aca83cf0b1624a48c78cc50d022b22662c76b2b060be43718cb986ba1eb2340c5a923d60214aca838b15320cdc1e794db11c9001e2c5918f09e6036c65c959515320cdc53791f10a020214340800719891a0619b8681198b2d6c76d88e481b7162c8c795950b521f2c8fb91f91f0a1c8c27984a1095e15d40f880db12e60fe40938762997304545649369157d32ce00b811496bf044408b82a515311e562cf811906961e522a5c54b29a105be0428cb302422a6208fc3b307161aec76d83d881a7167c1d9838b16be0f644308863102605bc4048161210e047c04180d2996702141d9838b0d76545c687881310c20f6476d8f1f1dc22a12640c47521d93146397906e94c30c340328a6110e92c2e1da8b0a968310445a0840e9767168c5d94a61a1120c34032861b0c32049c06fc0df22d120de7b3918e903f01dc03f805d08cd1e5e40f85f1113e146423d84108ebb0a141cd942f20fe178c53042f7872e1c5493c8807101643f441b88510fd60bdc0ea87968c870e648f745d98dfa190c3ae85d8989f504c78887fc8403160c404820126be421c32a80e501264bac25e438d8b02226c07784f7071a20ba455c583115530d60fd825c95ef4b7c4148af69827023c1c04b09875648748a2897316113016a2a8b4a840323d441883950f764c3c1004bf3850e3cd2530d365186910fe7408a61087e310a5cac11702322e525f5c5bd228d2f8e6ca8d9083bf09740ef826097af4d1c6e94b479c361afc70e4b13983643c46c341f983f2320232ec1150cba55145a3465d8cba196c5894bb589e218d423387ad11c2547a5c5c63509e2184c3088e8b2b1d1ae632392190d71027e5c5809e975718048194b9b976a350a5c5d547008254ea5b7c68f010228445b5c9cd1a852d8e98c8d7e964f351c6ce8135180927c66b78e2f026a310a4c9c9930bfe18046ed49939ce6181c6f448e793e2239c55b47078f861f14383899281bb416406e9150964b0e9ca394b0b870e532c1eb467d8cfa3cda57ecb0b24752506a9c822a80530e5c4a0802880031ad400040298b4a160432d8397260e00a257dc6391c5618fa57cd09b16c52ba61a6835317552ad671e8ab51c9e1b247254ab59c7a2ad43618e4895bf04ac8328d0895a70464a9b4ab58d7e38f2523ca47019d073e0e78be3198a06d465c41cf839e2f5c0db8bd4839f073c659443f887e3142551cc4f098a2fa253ccdad1bbe52646094a61889636023a8c65b20790bd61c58750847f065c1db883710a20bd411f4a47a02241d4515c0d5222527a690480a8829727240a5499d87424afa4adc375261925062d294ae82c7211417185ed02c524ee5f58bef088a2fca483c7571cdd23b6593834d06762e2a473c34d066e2cb2455c65b21fe4592432c5f11e091f865b5869716dd1e6e1238b9a8ea351c4ac6469f818645048ac466b875219b44ce42a58b1247642d383590ee6524429789a5054a40522f0c34b2965143e2cf865887e34d4c23643bf8b520df40f181e713d2439a1cec42d2276184caba437182220d3c84042439156456a11dc757066e545c409833d10c20e72092c3b52acd0456092823b010a04546878ab4822b08ec04281190b3e049408a8afd02ce1a54515874f03b22a8caca903515f1045611d8085022a2bec09283c102ce4b1c515423b84762ad44a082431546045c1dc823b156a045457d81250b0603b47d595370e9e169434a8afc84e313f4282810a848708ec55a811515f60494121877306b2059c3d48fd51455090e11d8ab5024a045457d8167268908ee2d3811515f604941d9834304762a8c9ab8d2510c22ba427e928515fa56543bf8af9130204440ca415d82ba189a11dc125022a2bec1a18117032a2be414d8391259e4c7457e886123e208ec53c41958e2e157208ac195156a0ecc09281690756045457c91f923ee2ba48ee87110e5e03c41218afd0cd62a8c1b88865102e121c91e826904e20fc405d8d1086e306540b4811515f20eac1df8085024a2ad48fb871123f22ba4078824315fa19ac55187730e5e1c8c1a183b3109652341b8829907e2121c4308813106e4fac91e81110176250c2478a79048a2b7a247c3c912b50fc613883c90702078c5924271956a29e41388a46848706540b4811515f20eac1df80850b4e269426d91f70e5e477455a81252b2a4424551824314f104561d58125032a2ad41a183b3070a123c574807515fa442486f8a791546189c14d815c80eb03c438c834307660e142d29449120e4eb4431886507e250c43a8811510921fac01382c30f36178403a448f877e02142d38195156a049427e848f0a1e2bf2247c3ab077e02140ca8ab5024a442486f91a90f7e468c53c8aa309b6090e313824324550efe0ca8ab51a1e04920cac12502e62bf42d28195010a0464247948f15f2) (ReplayFast.packedGroup 6 0x9b452b916b15920e2c159d239157d05be06283cf29b605bc56480c514de047c56383b115663d74560886300064b2c042416f818a29bc1d88115157a050c08f8ac7079e16248b58a570b7e09b49418655068a1f141d28a84823f409c0cc8681022903161598199130603140f783b3022a23dca98811f022205bc2ad857b10c22b0440989811f1a1dfc54c42b383320f341e78ac9206205a20ccc087159503160438acb079a031481883b314ae2b241c5819926ae4c743e34199932e0a641e690311592260c08a83b310c2218c409884911ea49a4ab28085157a47c496b80ad158e03941a8926515824abc5428717291903161e685a914420e241b882b319b21f6c3ec8b55169e184435583b30b460314431880928262d5c49c8659123e2a640cc8b52818b50444c280c486e3260c1b888631592132c08a437194422b244c1892d022a2afc1b8881310c2132eac68a3c86e3168c1d985352545031656395951531021e2ec8a57076a021c55f85a10f9a24344358b3f275d021e3a788ad0bb21adc1da8a57157e168495a8a6f06e228842c18123010e03144098ec1010a2a6491e93eb0f9e169c05d84cb02221a446d588591e7e52d21b8c8ad0bb20dc45ad87c90ece2a149678a990f7a03f45478ac68ecf1764456837116b61d9a456c3711591173633d85cc8bb30dc4564838b0bb21d9e6928ac10b230ed49ab88611d820d0c2d28d0f24f6164484045d986e22b241c581ef0b4a196454c890f14de3b0c55f43718d6e0dc41c3811522d6295a1b8c8af12fa1d9c5638589076a22b41d28f930b661f143958923157e168455e8ac108ea1764761857912e22a64537808522f60dc451e48ad92fa1d9c56383cf0d6e2a1455e8075115a2b024beca07115f2b1435bc97d115e295c35b8a3d04fa0e2c75d8abe92fb28f41da8abd05ea2b243b38ac71fae2184760915f157d1ade8018ac88bb3435c56342c1866e0ed41c595a50d6e2e8c4be82c1024a176477f4a8f876a0e2c1a883d710c2533444e8ac093b73a9474c87911d4d266e3d48d010f5924ee5a7916b151d1cc639888ad1276169c27e9285100e266a398c8ad159224ec20f873093373e4c0b38a211287160489a8a8492772b1c494d395010922b656388ad21ae2a62456cac7115a22744308aab13b628f2456ca6f057a22b4487c2e714ae1f1e3e38a84915b2b1c44e886128922aaa44ec5a50782204c76093eb0f9a54742c8c1110b210af615e881527d6044448285a507822b1ca8e87cd0b23243c04242bd901248445108167158e0af4409886123722aaa15ec59111ea0af456445919012484451083ab27d604442c88dd32646021454c85a709fa26043c088ac8f8f3b8454c4767876a1d9c1c2834307ae2184409803b24d2350a3b6ca210f962c1c040876d173a2dfc5d78173071e16045db81490782201ca9a879b90261f1a3b6ca2100761db43b3889d17422e643cd8b60913b504c405889d100e204c2be8bbd0e2252043e3c173159602145af93ea8edb1e3c3d8876d144215f42c49413100e202c409889d0cf245e43e383a91bb248b416482e90e222e946029481247a4fac54c8b9f017604443b881a7128636aa466cb7d28262eba457cf83157d1d9e3c7876690db47e40b447fb82ce2c1a3decacb010a1ef41a68a3c8f7b0f04934881b1216456c409886123b61db65648767950a1f2c563473182ce28822b5c56b2aa919de2d3899a811710349a08c5080771ef401d867701160f9c7ac408b807619dc5de808b22d654b43d1948f0f96233403f87308e6724ec3998d27089634aa399c449088e34ca33cc0b50cf11cc60408731142234dc5f884491a511cc605a8081160e19e69198c6c8cef05a4045c03b01161f2c0f6c16706b900ee045916b0f9600ec27784f10cf207b47c2892907d64cc437482b902ce1eb430c876f0c2e1fec042807f29fa19da0f6c169007619e404584f109de45ac3e59287177a233433886650dd21c8c03f80510f5a1dbc89d94fd03d919e63988cbb0dd21eba0d5c1ab147519de54c8b31168a4b2458d4497948628dc8168a3a83db020405a812b20ca2c1c9198c668077022c41087cb234604ac5038677176a125c03f803b02ce02040f6403b8116468c4108a070cee2ed403f916b0f961ef40428169007624a45848629085e1be43d683e104d21d3c30c8a99115e1d9c4368b1a8cef022c41085890b6204ac2b7867703da3334020906f271e43eca714677a0c23f7403f87af0e623afa0f6ce7b1a1106be1a3833b16e1022e6ca86710cca217c33c86770e661ef459e8167075647dc49487230c522c240d781f12a0a1eb47d9808b03da351c63e8129091d07b659e89290f7a18a46ca86710cca217c1d587330cf206bc0f887ad011618742c4808d16124ecc0b38b0f051a1be47ac8d170b5a3d6c217408b834e022c18341af9b2a2cf43388665125218a442f87ad035e1ccc6ca86710cca2cf449490970cf22c248fb87230756059c42f87bd019207b40d38d4718fa3efc24741ed8e66365433c8b3d0cca24a43148b09035e425c2c483ab276600ec0b3876d03da2c3c1468307180229345198a41002228d259ecd950ce2199459e885f24361eb259ecd950cca19e433b92491b212c5e558898f150516fe5108aab14ae2af42df8a6e929f3c5c95b47bd9b2a1b8433b867118d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3214067885090a7124405c812b0786063c321874b23ea513c9818065112d21461ac83c30c5a32145e781ad289e26e2411ca410d2e29323fdd36d15dd1f865498a95083e286a364c6f5022a36246fb86c9168d0b5e0ee867c82af0e8c16b81568d9337dc36186c91c411f3630d806912291f1e09b8e468f8748fc50d47058c1240741d4894b0e0a1f0a3decad506a22ab234dcdad1862071c6fa4237a10a08dc34d8a7e8f3700dc355476d9c9638ec3638df88ecf3d248fe4755823247123a0c7e10d32214a399c72925511b1657d83e088e33c3462343e187c211c400344e389c6001a35bc6c50d6e37d2362c6cf0d8a38fa398c0070e6622e4497472d8b0224c40a346b78d8637f2355c8df10ca1042340c7f51ff6097220cc419000d19e622c92408bb3502411245bf9d6a10522b9c9a906ae15ac579870f129115865e380848a834324797453f949a290c5258a3b1e162922039c073000d10fe237843f000d14d6033906c88d711ac72f8006899753f400343fd87fa001a1d8d5892ac90afe2a085610a7d057614d83b306860e140ae42b38b3e36da0bec3a32105031638a9342800f001c159408f8cf613bcaa04007811e03140be8007291e0afa003c0c5011e001c15fc3b11489001e563817d000e54b40b980c5150a2b2c4bf93951532083c042400782fa05cc00382bf02fa001c2658bbd250e031404783b11442438c46686bb0b02484489a893a800f0ec40038534899705f41d880072006132c29ad48f0ed9132e0be9003018a023c1d88a210996250c46644cb82fa400c0b982bf95961cc455e417d82fa0314542417d811e0ec4510941715910316062817d02e62b2c1e085a50b124edc5638bbd0e564a1c04783b114422b04077957319fa20fc4198a99057e54b4801867d271a2d6215fc3b1246645ac0d8c2c9036105f606283b11442023c5649279158103167c98ac9018a424c1aa82a30732023c1d88a2126be03948ef93a30e5a02245658f811342096499e40c58762288404780c501ca4d7c7c98ac8818b2a641dc817d057e021494d881b12160314565915b158d0afe0be953b0e72161427e85272a76169c65084cb2872185c15f9150899732842c284fd0a4e169c4c082bf9fb22d0424f88da82fb16142d486951f0203140be953b09fa1d049048e5682fb1a542c28fe70e5a1c2429440c58b0a1ce41ad87dd1d9a01fc56f408f811e2a14062858902e6201c7608809276e2b1c565927b12a61d5454c40c59592204447f83b114423b4c0be8abf100e204c042929b15320314047881111fe0ec451082bf130604545428ee31102295a15fc80710263de45b38823242905f638880c5099605f4563880b10063e3ca9d8a9901ca0cfc08b813c818b2b2c15f84cb02fa2b1c0478807102620241d88a211ba6107c0628b80857f0afc5df44cb95820ec45108ac902fa44a456342bf82fa2b1c0478809018a2e0a15ed4cf13b505f64038813057e201c409808507a205f42658a9882fb0d643b987ad0f5217940be909318fe309c30781ad051218ea0bec77307a2023c4038813170a4fac08889810579023e403881302fa023c04282bfa536374c54c95951595023e0be880b10062b1c29a82bf02e62b2c04788071d82204c6e98bb923222ec229ac81111fe0ec477b8a20857f0ec45108bbb023242fa0bec3b11442202c425817d15320afc5638b4b0e221c5c5de8ac8857f0f440be8535153105f62d38531011e0abc0be83590ee61ea43d685e5057e161c33c857309fa51a43cd8806857f0d643b987ad0f5217941e182af24b61dcc3d687a90bca3e2415f84f319410afe1d880070eda1d2a0bec2af02fa3e3c4038acb076202043fd8ac7057e1a3c5cd42bf8b4e4a1c5de85eb0e921c14942417d89fa3e3c2d38807250a2b2a047c3b11442204447f85bf011e0afc2ec85a709fa05f433cc3590ee6396c3d645d9810a16fc40388130bb22b1caca8dd3159517661d88a212416023a15fc08f0f620abc1d887fb01020afc563868f0e2e34f215fc2bf0b7e5654565808526ea201a15fc2af076202043fd85bf057e203c1938678857f0ec4510808f102223fc0becef7158d023e047817d15910af62d383590ee608244e7899a82fb0abc1d880810ff645aca968678811f16fc1e183b114420e3c405884b100e204c2c28ac9250e05cc5de839f22d600eca9686650e222b1c1a580ed057e0b0c14c817d0b4e13f41c08575011e12020becacb057a05f45ae42bd96220af459d45bf9532201c42885350d2a1d3c4b44535900e204c265d32317663e32062d0d701890ec60b382b286e304f42b0937b10010bf65b98ce88567001c555416f89de05bc1598b7319e2130c67342b39d12130c6b8416fa1de564c658411f86a64f7a062c9531531021e27e9538800f021c5659027023e1aec003811f018a3c7c563835107b62184409816f1ef22afa0cccca1010905be0628a6e823f03140b78199023e26245b4411f823e2b1c1a882fd07160ec415942fd958a409c0b79145159105be08f8ac706a203140438acb14de0dc40b78a85070a189c4728a991f1e02120b7c11f02de28840438acb022a2b1c2658ac91f260fbc17e8ac1010a25dc54c44cb823e05bc5108371018a29bc1d88abd158e0d442bf94cd25964604560928f01090dc60628a6f0762045408f8ac706a2) (ReplayFast.packedGroup 6 0x2ac42648a1f1ba6205c42a9071152e18d42b4856f0a4a4ba49c7958f081222e40a8885f1f86192c378449391be23a401d8ab9097e2a0c55682fd156223dc55784750b4e02142d48abb227229b448a8a1f02321a4c24988388d271954331869314a9245646f84c911d112fe17e8ab10ade49c425f8a1e892723d444285690ade124ca3b83fb0e221492487c09d0cc61262474caad05fa2ac455785a91576045434b84df11d123de2bf8581157247e450f48e98b523a247508f1311d2461c7fc8cba91d32ae4828954a8937126c46fcab70b4e02142d493951575126e0498aaf155a11d42d380850b522aec2b782fd00762ac455c857f0992287c46f84f10c6a053c6e99069102a0fec442849b0c5f195431786f091bf169c0428119155a2abc20c84dd0b5a3d8a264c03b1572160c2d48abb0782169c04284bf2a6a2a0a25fc2fd156216a455d83c10b4e02142cc85690ade49bc0728ad285fb14242d38085156213dc55785a91576166408c88df157216b46e98815102e56bc453853b099212fc17e8d7291bf2ac42d380850b522aec3e58a8301e20f04a598347147518be2d380850d2216a455d83c10b3223a4317874f11bd23a62d48abb0782169c04285990d222adc3a988df9b9a1f42317c5a7010a1a442d48abb241a2a5c557803b04662ae43178a6d11be2c12317c6a30d4e20a44dd862e91bf169c0428aaf0b321a4453680cd1412030c40c881d0fda136455695410806406c299c41919c5136623a8d510a66136245ccdff0b4e021434885a91576483454b85990782374c40d890b0fa21d4c55b82330e9e20643f6881d0ade162c0a788b90dba191c90787a500a239a42919529119b01fc21f48b98b4e02142d48abb0ea62adc01d8ab90e9e2abc2cc9303155a11d46a885330916133c666958f09b9227e3818a0090ef184444f47198e32021443b8719010a1c5428483ab074a2c5c50f487789ee437c8918a968e333e3c54b89e1143e0fbc8188115079a045c5368719155a171c5574719a0620f3453683ef022a400c43b47158e221c6438a8a830b662ae2457cd7b1d451f4e130932d0fa63c52456cb8d0fb522261d4894b25191fc62c28c0c837b169c0de915089cf399472c44e594762bc45364437886e1392228c43709cd0ffe21b83fe884710dc2114421886e1082003c451000d01c603880068893112400344e189c2001a26ec4dd000d111e2238006888b1114003406f80de001a221c443000d11062208006887b10f4003443b8876001a21cc439000d106e20d80068897112c00346258c4a001a310c621000d1db61c287f0854f0d5c15347058e0a0a3a35bc6b70ed91a067a586808f4f23a45f14797850e2bda0cac34503291dae3728a468ec71954595469f8b461a7a2d5c5ab1dd91cde1d995368e67168c8c444ed8f924212274c4ed2015134e14384d281bb169c06e439d81b60e72013c02709d1090e1da82428183168c060458f8b1e1cca33cc60d0cf101360268baa851f1b74147472f8c1e27ea32ec58913dd15962f3939c8ac7168c88141658782059226bc5831dcd134e1e489748947432c6c343f19e1254ac1f043d18bce3e1a156c01513bd09962488746837b16142d3898109fa54ec30b85271e9a00243cb40db8ed60f440de95952b0647c4269826513121c0425190e12022036c3a5835d0f510996269858b04ca0dd41bd91f12b0656542d5856309ae48748fb8f850ec6036c44482ad0e5e251c1f58ff10a0a0fc22b1c5ab09a6162c2d8959507a2331226bd1f12b0606f43b584d7000e03543d284a31d09135e2d584d30b1616c421b84f289a70f440b444a3a3e2560c2d5876b151a161482c84fd202227a2238c4d70ac6134a17cc5a31a350b8e2388e3885b753d43d341bd8ed606f44df80d52b06182417c91f1205506f60de85ab0b0e16c438080070ed60f448f882f904ca0dec1ba82950aca560c16d87a502d201fc15a92d723f6128c91494fd0aea151c68b41bd8ed60f448f882f904ca0dec1ba829506fa560c3e581bd05b61e943d68737115a414475e922885b70354304863b0e6e4a820dec26506fa0dd41bd82f923e2560c3e595950b5622bc17182db0e6e1e8c8288d931d7a38540de865c915f09941ba837b05f2560c3b588ad274628ac3d648ad85a61e9406a86091edd195e07681172292156c32b487390e6473a432c765136d214e6b78e59188639dc4f18dda90a3078c1cd83c5070108de11b81148ca319442ba4685991245d43ce87ae863b035c09387731f7d060e0c18c89063a1a143cec46d087e13ac666468581ae10d403387ad06b2049a18ec7af06b20d6c18e4183830618cc31a900f0f3a059c3428773062e12441e180d7020a0e6484982dd04164b72342c167025a04ac57385851942117c5a4418383060d641ad87a3063b059c096c081025a1614342418382ce214442980b9063a060c0b3885110a602043d490db18be3f62429cca108b24162428c49110a10c768dd85a70639060e31681ad0f52436c6448635022a060c4fa485181ae04ac0b382f102090c76095835902ce124406a84eb23762dcc2b5831d0f52214439c874703110c7682384eb02ce0f0c06a86330c6a10d418b831d0f3a217c23484030172477c42980cf022a284411b8d3a90a7077c1f28fea90a318b4007812b06b218cc31a87a910a6)) (q (ReplayFast.packedGroup 6 0x1bbc2498a4d14ce1bac3d8801102ce3e6451888150b0601cc4048bd517ca07f498841c3832e05dc008828b051209a40e18a67149a070456c84ef019a3ee40e7807f08d6427c1f38bda839f01fc85c8a4d039e427c1f041c183b6137423a81c1069107fe26e86630401070e7c08691032e0a2c13481c3236a28ca0e1c01100fe0a24066819700e6030c5f4419782ee0044145828914822b940b38f810ed61b84373819715c218944c48a2514b62b347e88c9c832f0e74466417785160a24134819703fe1ec40bb8a5b14e6076c0b3820482ef16940cb8011051609a40e180c30d3a0e4c0bb8a5887271a7406183c109ba44ca0e1c1ff032e0a2c1448a71149e15fc3318395038652aa100c07f00e631343708c4a838700440cb828914e213740ff828b149e198c06681c308321334042820119da328453a934107fa337a100c6ed19f5070e0ff82890516293c0cb8a710cc628d400882010dda1bbc73e90b91bde3aac0db81c31b7642bc62e42018d2207fc144828b149e065c538866304021bac7494201851228d40ff87b1032e004414586f1243201fc0398c4121723d348e58a7883ff0a240cb801103fe28d45398a7114fa1374943803b0dd61bb453d86251d1d07fe2d283c1032e0044145828904d208045718ad714ca47340ff4201851203340cb8011073e4a1c01d86e10dd61bb41008a4115c201fc312807318b50806061869d19f233bc222844b19c21e6c5f341ff8d3a137422641c18cc615fc1c98835121d065e277826905120a2c008952d24ea01fc2d380850ae218a42cc80cd0382065c52d8a3302321064061807317a643bc5ee41c180fe021451a8a7d00e604640e0812b17f107061e08f410232160ca9a953714d20394321419780fe021408c81ff14822b8c03981c102562a7419d819717f62fdc81b8bf4838304640ff80e9023207fc0ed85832a86374c544881507320d54151820081d3059c5124011851207042b885a90b4e0214008952d048a03a453f8b0315de0ef43da834982ce28c2122c4f125ce126c20186eb19ba07ee40f83e081d307042d38085023209141e081fb002207042d3808504d20d240ff939515c20f9c0d080e915b50d2612283c10382169c042828906924e5453d4349851200440e085a7010a0f9c0d080e914e909160fd81c10b4e021414482690e9e1d4c3af824503fe29ec8828a6a83ff076c0ff424595c2441454e41ffa2b246bc12241fb8382169c04285a90b320a2c1448a5b149e299c08c852d22b20ef434e881b1216456c3e8910714c500460e085a7010a16a42cc828b051207fc0088a5914b6293c5328a67023245641de80c30d3a206440d881d0fda242c26c87d0802307fc0e0828b051209a42d380850b52059c0fd81671ba6205440490b1002225bc50c41ff807607042d380850b520a2c14481ff14c6296c52784ff14cd07fe01d81c10b4e0214145828904d220e47c985fd02ce0f9c0ff834915aa28b453d8fa515210d2605a835306921f0c6434839807607042d380850b520a2c14482691076059c41c483b8b4e02142d4883a838313c44d281c0907729d453d883f14fd20e60ed94b7102a2064404883b2162382cab9824514611ab65318a5d107e299a0e0c289019a0f9c0b3927512320a2c13481c10d5a20e4399886914c6296c51980c319ad21a6144828b0e6609a40ed820510d23e0400881fa90d309a44af473394ea286453d8a7110d2293a356c0db0c6a4e3c3d681fb0e221d3c3568733143229c453e8df1149d1cce6c081db002208165128acd15c63f4410246ad94ba2b6c0088a74838313c404287330c6a4e3c3d686ad129e070456e473390721ccc52e8acf144e434c53a47338e661e2a41cc0b515fe2b5c5328a2f1496473404e8c628e6713dc41c8a25144604643994839a4f24a04403478b94ea28645398a7d0af6167c0ac47798b4a1f8a3aac4912a22225a249d09f092519ee9a68a168cd304ac2488fbf2aa518a684f90670a97493442744ff8ea62c12114c167142d07ee56c8a67146229fc8698b0283532bfc56a8a2d15d6445c53141858f5e1eb444f86f881972cd4407835b051654641bd92ff06fa1fdc1cd81670d2601fc065912d03f606142c287390f5e1ea431481a9013e13fc16c41a989de0c9c7f086f6830b152c0478778819701fc33d875501961ce486d87790445032e03f87550cf643e43d787a90dd226acaab812b0196463417140cb80fe00ec2a5808f0ef208a4111875521b61ebc3d489ab010a54ac9c492ff0452088c33481850eaa03949fa90db020e4d7c0d487af0f52032c40386dd1256204c66194d68eab0b7c2c987270eaa04aa3bcce8d0f16164a3aac9ab26ba2532349cf59271e1fbc323889f272d19f603990fc899301dc82388b512ad0b5e16b87790cf90e4e1c991d489271bac0bf84bc85fb0e5c1ca8a1682df16642d485a715762abc04283c10926237c17e8ab10d2613bc2648a1f0146106408c8dd31ec6206c48587cf098e05ba349c5a7010a2abc2d48abb0c5f1d5408a449b89d63e42249c5a91576169c0428aaf0926126c08a88e90d2e2adc25fc7530b4e16a446b4493955a169c0428aaf0b522aec46f82fd156223dc474803b157212fc54183910926136c26e86351ba6205447a86930e2218bc3dd469380762ae425f8a830b522aec2d3808505fa) (ReplayFast.packedGroup 6 0x7845704187839e061a0edd3351439073e278807318ad061e27781672461043656b8a2f013a299204ac9830129026608c8bf8812b025404c8167021a061c06d8f8f07de2abc5708a9d11ce2b8c1d994cd022e15749478ada830f025404c816709e2021408c8aaf2a2e205c4018155027e05760398a4082ab0cdc1a88a9d2b2a2b82086c0950132059c5578a73151204340428f8f02ba2a72086c343070a16a4472826d14b645ac57192cb04622b848d88a9c8133076c1d9809925de3de493481868133076c04a85a909de13c426d8819102e204c3f688a710c202645388475021a02147c783ef14d63bbc53e410d8b46046420c82bf2952133a04cc81310c2076c04a80cd09de13c40618099021a246c2998084821b3e3c1f789ec8133030c40b885510321fb40ed809502ce16a427884db19020bec04c86910e9e02149c080db07de239c0e78aa7022e04340aa41cf9026073a0edc5a3012a059c2c585a909de13c426d8a0914da2ab440a8819102e0ef40618475190222143f688030d22026426887db270202141ba8a9701b60fbc08b88e7156e2ae4419857f027e039421e8494812b02540b44187810a3e3c53540998b3e030c23a8868812b025434a874f1f021a440b984ef09b60264042878b077a0684103409989b613bc7c086910eb2025434a874f0d421b7c008817309e2036c7c7871b01320fcc379807f0656061c10381db15c2320456a4207959e320456d41db877a03bc0ed85a3190220cc54d41db95c62a7417b8a40830f05dc0c381da81331d6404c8fa9190229d453d8a69066629aa04acf810dbe1b8c3488011019a13bc27884db012a541c1f986f300fe0b440ed82071902030c5ec8a3e840f361c52041db9b0e28d204ac4db09de3e0434887590b0a1b7c1e3801102e616a404a91cd0e3e160c0ed85a308ea320441d8a69149e0e6c3fb832b282e176440390f51131076e2c18585078e00442d48a8914e60ef41038a5b07361fdc195829c812b136c2778f810d221d642c286df078e00440b985a9012a0e6c3fb832b013216040ed8a8914e60a76aa185d90d9a02120edc5810b4611d464084d514d23b744474099959a2a1c538914b15ad025626d84ef1f021a443ac85850d421a9434a85a916a21f0c1c787e7159a29c449a8a591ef243b41de81db012a026440c847308ee0dcc3f683f513ca0a7c14e8471010a174420e47e7a15a02746408a5a8eb3288c50c8c8114491c7e56680c314e11a7e08b869e8bbb04648ae451183c626bc12e43ffa5fe4b021c6c57d01de13dc2ce81190782374ca9a81a1008e205440b87591012226c40188a719fa144409d853b071a1774016843d07fe1f9c38f494f87821ed24a4c7f5087d21f62d088ce8ca321f432846d9a7f21a5c36c494390d6499a0d5d4c703550d061a081ae92772bd455d493989ca09f408a49238c1218fc31d9115016e248a498cc571cce10f473c40438c0a010a497ce5d188e10f4736492d8a8a44ea495cab714f609d408a4923aaea31e4808451b9f0e146c48ac5b9121f22b40098f4c8b6b15ec2da4445922a243c2238445186524567138c31089238ea487cc2d089638a245ec35300e604fa2afc38511c9106eac0855f083611045f08c1518aa22f45e8455f9922338c6ed934f0abe39ca483cd6f1ae611045fc4633886a1fd4190432d8b7218cc19648f78712537a474c5a71e4a36fc13f48e19cc6112474a48dfa5f2537a43ecc130ae90536077887d27ce053241ec33710790476228811c915b16ec20584808fb322b43ec48d79d32112c74448b99cce3a242238c56915f0ff473348978ee655fa44ac3570e7251aa15ecf55057a3d32434c41909a11e663108798907f3634579818490771604880411f85fa047a340cc571cf2110c74c449d8fea0f244ae86810656416a244c1e307923b8424442c5850a0f140f1839b093a497495c8f0104460b148aa4839893e146a41ac39b287d207e1ba900c903b43ac133479b8986131466d40d1876a03423b5c94d253d1d861e28e368d9b13f444c4301873632140f18a5f0601009e366802685e717fc26186c705e51cce1e481e326dd1bb62d3927c8dcf4a2c17746e1a6423a1a34ec1191959190e0a78592826704cc0a78ca28c4b42ec371826087a31ebc76683d12a8d14b60568168835f06bc59183311631064e01d89831eb218d49c790c90fde1a8c11688e1032626eca4f44ff816a078c9dc44d9935a078c61a449ba5a616ca057c1e903c602ba249c70b0f0511464838b2d0ebe2d32226c03d08d510de16a897285e70bcc2114421809e131414584208727169c46d43498ad609fa179c89508a1010e02182f30ec10a2e44a8436851300242094205913a2182100cd611c5e14dc72241ff81ca49ba0fec815102612ec4309296839f21848ed41c39df64cb20e0c8af1ce9065e278882082ef1ccc53e401185160a2400881770382065c51a8a73149e29fc7c086910dce070c0ff8a70838705dc14481c1032e262453f41c180220a2c14481c102ce05cc7c08a4b0ed61b9c4c48a6515c628bc05a8ad709ba027464a862515fe036c1ce80850832323a0e0c17700220a245728a4d16064a1c01d952d0dd61bb458080cd1f722b6431284dd19d5065e0bb8011051609a40cb81c30dca3e0453381c115b201fc3728f8102ee0a247dc80cd0516))) (q (q (ReplayFast.packedGroup 6 0x2f41e7878f0f7a090205ec0bb14460f3c03a8a8715b202f41e58cd915ae034c08a898314e22b343898f7904d207f4a7940d395b202f4aca8ad500ea2a1c1e58cd915ae02ec5119111147e0d3c13e819501a6021205ecad90176288c03a8a8715360e9408a80bd15aa0ce448b8085032a2b5c66c83cd14e2224c56641958176288c1c4921710c60ecca668003159d02f605d8a23074a045403a8a87126a1f2c06d8ad7010a44442cf812114b202f448b873714e20cac07292fb0a0102ee05d8ad5032a2b64aca83ef1535065603a8a8701762b543e58ad707164b3c54d82a306ae065440990f3247a0f2438f419580ea2a1c05d8ad50f962b5c43091db069a28fa05dc075150e0d440ca8ad921ae2a6c1208ad70176218490b838714b245ac77081150d6a29c205dc075150e0d440ca8ad904822b5c86b8a9b05464e5404285a50746204c76093eb247a46548e7811101761d3c34881dd05362c7c7d8932503d645ec24780f70e7a4c4c32e429b832a2b64409871f247909061d994cd23b60814567419580ea2a1c1a883a30b160ecc2d483ef15360a8c1e590df15ae4b2ca668085159e13f4328407585362ab41208331144601d456782d715b20fbc54d83cb20622b5c96581952522021203ac24105360cc45118aad068a0e14816808507ea2b642d28eff24e601d21fac3ef1f1e2a6a198c9e1053709040b38a2301da195c14d8a9b15ae05cc56c83c10bc20214198820f02ce288c14d8ad702e62b641208331022a0f045de871101da1e3c1578acf13d615f4a0982c91fca4672198c24102ce288c076829b15ae05cc56c83c10bc202148b5818714b2328451f8597159d0a6e4028241883a2a6c14d824115ae0fd45de871115aa523c56781670662500c511441d84822b5c56a83f5291e2b3c0b98ad902ce288c1c69413010a201c49f82a487eb2b541208ad700760454556838508e20fd456c85a524ed0fd6556824115ae11c456a959501b62a6c04283f522da4dac538424195aa090456c959501b62a6c042859f1a36288c20e8167155909061c88241155a34942c88ace8483090404281671446107ca228ace848316941e081190482059c5114471955a1ef41a187cb150d107651183ef87de2b5c1c5841d0a1e021220ec3ef15ae0ebc1e782e701b62b5447394cd159e045c2ae81950e224e8454343efa0620f3453883f5010a0fbc08a82750e3e232a1fac3372a2e167c40988611f4229648b5811504ea1aa21d2c9e1130629c434a874f159a3de440b811710aa446451f419b8766066a1baca4d10461b4a17dca490ea62932159ca3f07fa290a126ce992a5639e20c2cd8d0309082625c8d6b097a082423d8b3304fd03161148a55018a0214531824d29860bec52e83510566299c1da8373840a0f5a159cf8f14a61f04430881305650bee531822914aa093453294c3018a021489588ff10d60d44887874f05f63bd453342fb9f1e439c52983ad20d50936114824d02d10b5e1029448849b16241148a55018a02142d383ab1f0a47dc2f5824d09fa3e4c39489470aea29448cc8da12b761644533424d94c608a452a83ab018a021412682d714ce0fbc88482932452386216bc5a705ae065c08a91bb14b6468498f42d786a216242d385b123ee3e141d582d7095e54f416a8e4685af29747c2865514b20ff423c424d94ba47dc7c285eb0b12031404285a714a21d2486880f11f2a20842508a5907d61a240cb83fd0902425c696422982ce0314042824d14ca05cc533839f14c608a486b8a5305f60fa400882d7041e0dca16bc39f04520fa4008811504d205cc53390d714a60f042d292870caa4e3416b8a59119e296a1b9ca1714ba03bc52880810696348a17dc0c5010a09345328a1714c605cc53390d714a60cac1aa8a3314a203b41c782fb032e061c33e8ca114b90bee1aa8bbd022a083c311808124023da46a0424d849a297453181670cf509360628085049a299c0b38f8f142e294c001881505673e342d18a5a849b059c20f8a1684530f0c52983c721ae299a062ca63056629541148a5d0d5a059c0b98a17018a2992114ca63056629541148a5106e60bec7c083c70b520e6429881191afe1f640959093049a0a421b9ca63272a299a17dca63056629541148a510022424c17d895514cd0bee00890930a6216a47c089831232406c5278a5b019a106408c812b19550ace53182b325962992159c2b314a2298c1d282fb14a6437c53391970667242c40d951685f708ec53142b3870a4b8c531422986960bec1148a6502e60acc533422986960bec1148a6702ce1a548df8a1684530d2c8e0822885f71c4438b8bbd14c90b4697a8c84839f2a740618a6a830f073c2778167016a061c27884db00fe0b445198a15147e29042c0921108ea203441d888714964bcc24c42f9947228cc50a8a3f27f6293217bc11715490b460398bd0839f059c0e782d109de24dcada82f709e213bc26d809504da01cc0e782d118ad0bde1cd801109e2078c88f87f31b721b8c26542d189de13c40b38dc0839f13c403f81ce830f13c403f8093030e073e16884ef012a136c0e7826c85a30e6c9978d4b0dbe0b1214fc29f15ca2a545188b0305f22aa214fc5a504620a740f08a251512346c571429d943229f468d8a6884db28fc5208a4d146a3edc6404231953a0784535420794f6) (ReplayFast.packedGroup 6 0x2044280899109e62a7420491731aa101f604b8115000e000c2c0808901162a7c540838f01ea052442b8807154e204c0b98aa91ba6021405d82c914a601f451c40bb9042136c118408b86b2022404b81150286000c508808b292202ea045c089028628441ac9595012e04543c780030b0202ec3d88bbd0e22022c04280bd15de4aac54540bd871a263c54a408b8006025c08a808906b2050c50880bb0b12476413495950ee6208415287ad24a20444929808902862844001858101162bbc5458edf27d5022e30f882109b62ef4391858923b2195404481431422020404b8115000602f404589b915ca19ac070d10b14cd02f60a193eb102a206440488d519fa504c36a87c30d320b2453440bbab2a1e3c2c080e1017a02ec1e080850052169c3b98a930f521eb465a85e50e96201c49f886481c32bbc57680cb878200a205dc0bd078200a41c64089812e04543c7814300060e641ad87cb01765654a1f82a7019602140448aed071a2c0a065c39905460f0c1ad8773112e47cc16d8c270c1e01948478f6a81130f0c1cc80890cb60e5c13482a30b022bbc93c881111fe1eec38882dd02f6082c9bf8a6681771f2c04b8115000e000c54f8751154d025e00381430006004404b80bb06b6032c06a9093016a076ca7c8a9f07fa323205dc0970076001c0a18003142202ec0708a9f15022a9c1fe871d0a2a2284408941681c302ec04b80110286203c07080eb030e1bea075c0b51eda061c073c48b0005038604b81431422203c05a80bb010200ec00393411a3a0044a1f880f06b21ebc3d4807f203a1ba43b9955f0b260214398892f1e7a011402f841a8177025c008803b000e18d43f7865501760d644078d1d0f5d02ee54f8a81189e2a9a04bc0110076001c00185810b0a025c05d891911fa13c431a87ef0ade169c6c6808529ba203c54092ab155102ee04b80070286000c05d87350e4a038404b8011030e32842b58185010a54ac08c807f120e099424887f081c31c4401d814306b21e7c5408a9d154e1a5407684dd030e2cdc14f879714a502ee04b8011000e050c001807f01760d645408a9d147203b426e818700e6555c5f78eb51f0d02ee03f80970b0a1ebc3d48d5507a202ec24885931f0e061caab40bba0be43a4295409780220d6c39c80cb01aa55443d78dfb2155001e00380bb012e000c2c083b9030e2fb4650856b0b3202147c69535102a202490880e1152a2a24528875f241a2c14348876114d103862c2801106b61ce406a82d92aa102ee04b80bb000e00ec0a18aef15da0ee408b93230b4a54dc40a8a111012032c705400781c2523c2c28115012e1e3c00180e707320d6c39c87af0f52001caa38ca108be0f42003c74f000602140038b03241a1a5c57140e78b0a0b9c2c081430772045c0738029152a54d46028fab010a1c443a78ecd025a2602073cb0312222a4a070c1150176025c001858115de0ee40148aed26461f2c40a8edd151502f654a8857160502ee04b8143000602ec3e580ef01c2032c07d8115017a091c57283b70052283c52540e185ce0be419d811706b6142400180e729f20ff407040e78f960d6c06a87630d1635940c18d2081c334645738d5c81ab00441ad8af30d2502f653f877914f902ee04b80bb01aa050c284808124b2025c0018581177a1c4405e82c9016a31b4602923e817b00ec11b80cd194a30149948a688117142404583fd1a5902ee0018581017602f206ac09701aa162401d91d9177a191c2f586890592033a06ac097017a025c0018581017702ec60240bd95261de454a40bb8e3a04e45814097812e036c0428173000616041dc80bb2a6a2a4a05dc0bb01b60214090859f0772025c34a874f02e616a417380030b02050c961953524d254dc5458815102e03942c28bed101223d442a809524220454528939f0e2228dc294911901c2214414e40bb81b602141dc87b5012e036c042817329762a4a04bc0db010a1a543a787c9079e000c03a809726f20ee40d04097878e5464008811506b60e6406d80850d2a1d3c3c7800680eb0d6c7c085a90e722fb43d780d51085001e1cb811b055e0ee42cf929b0f6a54dc40a8819102e039407580e7101223d4861887f10aa229c843939f012e1c4416f8299067a0bfc19d81370a7a0afc27c8055033e181c3f485c710f6237421185d30a1a138c00340038006168c566400381762ab405e8ad90d2a000caca80db05ca2e546bf400380ea2a1c05d8aad02ce288c05e8ad90d2a1d3c0b98ad7078e16a41cc8ad5269a2b3c2c2800315360a8c7c78355010a453408c88a50a7a13d4328400381762ab405e8ad902ce288c0b98ad715aa4d3456782e7022e3e3440a800301a704ac6bf40bd80ea2a1c05e8ad50f962b5c0698a9b01762ab42d2816714464474042841f0fc62b3a05ec0bd15ae034c86b8a9a81a701d454380bb155a059c0448a22817b01d454380bb155a059c5118f93159e435c54d90930022254c40495730362296205dc3cf00ea2a1c0698ad70f961ef405e80bb144601d454380d315ae1f2c56a8389242e2184431889d101246b2069c0bd0b4a02ec511893501a60b0454d40d381a62b5405e80bb14460e241d98075150e0d5c31e83d904d2048c25d8ee10ffe29c2091c0bb14460e241d980bd01a62b5403a8a870c7a0f64134835714b25364a11812281a7)) (q (ReplayFast.packedGroup 6 0x346ec899523f20fac7c2898d07920e9c0f18ecb133e54f410f825f1e961ccc30480c880bf00344c683c903c651941d3812f033254f43b4805f13aa087c8ee41998792078c0069465025e0c5c4c6916b074e162c0cc888b0dfe183413390eb20b21c1a0ccc12f001a26540b3898d03c60f241d38f65033249fc39d8191191245ac8038889038213cc8bb879d084a3a5a0e0c3e1087e1aac9ed8e9683330e9c2c58706825f00341e483a703c6162c0978b2501fe1c1a097c00d22d6059c1b2832511221d341d381e307923d9417381ef025e122439d8191033222242fb86111e06099c04288b5023235346b18bf71a8a175c0124199848204be006816706ca0c940f183c9074e162c09788b51bda099a097c3a70c8654f2006c00d02ce06643a68365074e54f4050858b164a070409789e7154104be1d3800d2a7a059c2c58b25014206641b2874d038227e4042946d062e04ba0e0c1e307923d9469181c103ba411c3e38c3a83bb0f2419285930f0622d40ee41c193ce2d8a0ccc00d25ae0e9ca9e80a10b162c941e481e32b2a06642d38d8513ce1dcc2aa8ac3084e0174288806311620a1c13384f3222a0f820ccd595074e003496b953d03c60f240b3808503320704a17828703fa000c08a821511c6412210aca8315722aeca23943511e50706290828f04bd06661d3800d2a7a162c592819900ee1ccc10b805d208e059c04281e3038207f651d8d0f146d07060ba8fc31ab236cc0d8c1b71aa506660f183a7079200344ac8c571a7e0e0418187c6819311b426540a785520e02006c1e307920e9c7b281b10382003400480ff014e00fc01980410332088c115949f019208c40fe83f905161e943b882148517162c2f1828b053216b410588c8853316c42348571096e378a145d2471ec247fa0fec3c90ee615543d2860d03f908c6181838081930104019800901920c743d441fd83c6271c0fe40c98012002c1e481e3064a14bc3b880c9001208540fec28f0cc107061d38489036207040f183c9074e3d9407c8203046209040cc822b03fa271c147819504ce22d487593328483059c80342318362070410181670f5a1ebc3b885230a3a26ec0fd900703c60f241d38f650b16066411585ad0cde54e2101cecf21b61eba0fec3c90ee20c943d487ad0a3a182430686ed103906ce00e81cd0366353a0e0c1e3074e0f241c08303036212247e1820303fa0b9c0b3858b200e134c11881c10ade16b429287a303f508c68678ecf0f4907065f68981010a0e9c0f7858b045654e428e87a51bc6119422c8705038108567a784330995080e0fe8167074e078c8528203082a17b410a4203836242940fe8ccd03c60f241d38f6505ce059c0f783811f860c0c4c08085040608c44a685ed20a2099c9cc8ffb038336cc0e085df1aa62ff401286010c0a181c73f423183c60e9c8528167042b401c1154203999a0e9c2dc84112b1e3834803928c83fb06c40f183c9074e3d9417381ef018e02b40fe822b138e17dc3b884890406100c7a184a500fe0e041c98303010a1e948008bfd1aa636cc4f981c08407078c1e483a71eca02b411589c70ee2162c1c083031302021410187a30a3a07ec105c58b0942431a101c98103de216c275807f0f4a54ac5fe8db309ce10f442941fd815a0e9c2c590cf214a0854aad84888193078c4e380c903bb184413341b182ce0d943a68e468353078c8ab8f00833f13cc22241998c8220a433a8d4a832b0e9c2c585a704e226d44a0417b8e724efa0a4c6c31c4504e68468da4826f10646b7412d87160ed41eb8eff10c6156c97b410587c2427c60040399ea6041401f803906ed048e1f085e30d89048614584228207141413f40fb818a080c00140f5875245dc3e2894b0e0626da075c0c52656045205ec74116d902ee62b8e6708923a6201ac3c9050e00d2045c005022a000c8b288f31026022c0778a9f012f0ee408b81610b462b6a045c005022a3aa4001400580fa022c04b8397000e0014554836b15dd00164c180cd13060e5c05d8005022e2a7c54e92a714d502ee0a18a11139a1a3c0408ca70176195c0e740bb95020dac54540058d2a1d3c4c1801107e60cac4de8a9f15b629d452180051ef1025e00380030b02061c6508085025604648a48097010a2aa43c392e0812f32842c280030b520f1c34a89191fce1c2c3848d7509ba2a241cc8650811701f4003800316022a942d48f8113061a4453d8ae108ea022c48c84dd0d3d022e0038ae1109a2baa03ec07d00ea045400381870b4a022c55287e3223a0664575408ba1ae4d349ca8199153d01f603a81150022001c0a19093030e0f0403e8b6f272a066203ec1870022424c00380030b02050c54894172a6a201c042881319422bac0d48c4f0caa0c047d640758196000a003c07d291e025c08a80030b02001c03a83c10196022454980ed196a54d44038085102615b2044c23306b20f0c1cc873905461f7444a810305e21ebc16e877107fe42aa03ac00706b2565403e948f012e0454001858116060e5c32d8075010a51ac44a8711134e2a5203ac003012e045403e948f000e5654581865b06b216040a1859f023201d46428a7f077a550ca9b9237152901d605a868b212a325a003c07d291e161404b8115000e000c2c08aa701962aa47c080db00ea463c0428a810b3e550c0768cb514d6) (q (ReplayFast.packedGroup 6 0x238215fc3c903bd0a9e1b289c906c50a960b5905f087d0a7e7448c57088239e20d1c4b908f61aba0b6c6fd0085044e089816d0fca20ac08b81a2853b34a461e81311ad90a6e9fa8d348533044433b428f89222562145c28b0d7a1b2c711428b9d5a1b0470f427f9eda1a02138cde1214909061f08967087d08c65368a7d14ea0ecc8e4422d84ea28d210fc223043d08ae7b385b082d708944b384fd0b4e16142ba891508223e1c004816a844b3db4206957d081e16e4930843e84471374001421f842a021410f81ec80f3169c03c421f8b4e087c21f957d00f3161403c421f99423db210ac4191cd9080e2c384b70ae216c20f6c07f03bb24bc0ee8c3d0872310a0eec92f0882111c72c41c191ea3e720d7c0511052194a0d4c63f1b16017c70040bf817e2aba0cfc43b1d31066608a8a4d14663e0c520419593ae2c0a0b5c5850fe2002c4d9410b8b4647140cd8aba820b138408a41038006045426f8aae80cb169c03240ff8bd63ca205bc4fd20d1029e58781048137178c04d4087876a005c8cf8ae280cb1614043405f8bca02dc3d4405b8c1a3e2a02bc4c30bfe0482026c5870c123aba01fc5851369009604e8a1e801b162c0f183a702ce009401f93b3001a54f43b4804d0792029a026c35d0256190a006c167001a0d94012803f1f7e02143a6946c801b00340b3804d06ba0e9c0f18306809b00fc1d3800d02ce078c02b834107923d940d383151ea61da4026825100b6080c115405b9bb2016c0288b7501fe527c3d4405b8bc617ac3d54057804a00fc7df83a7010a00340f187f50402186418a8874807f00fc0b3800d034a0d041ae805b00ca01a400a8025010a0e9c00e8201009a470c7a8403f801a016c0328167034a0d742c94025801a059c1d3858b004a54f4592904f007e0694032835d003900fe3b48d85006714144744025801a0094004806900ca09c413f4025804a00340b383a703c6162c9d98769009a0a1c128824f00ae00cc08589b11d960652019c3a702ce0034012858b27661da4026824f00ae008c07f803f00823d440f1822b0caa169c01988c11ee609441438269045e27641558313060e069c80a8889138e527c3d58b270c3e493c22c816b05c6017c08a800306ea137c06bc34d155d017e1718c87022a000c24684df1aba3d5c668405786ca3e5c1899332809b0e9c0f181a901fe2d0a019cf3d1e5a4cca012c00d002a4ffc28280d7004a21d4019830f266500ce2d38552804b169c30c861b0ab100768038592801b00340b3801d06be272c723401d803a0134738800d02063f647de80570b4e3ce4561804d003a00940b383a703c6162c2d890070066017c0ca4103809a00749994033850e13c40cc88b72572164c0198102833313c4143832703c626b41308225108617ca02fc057009a00341d381e30ede1d948e189c70702080c4ad4057801a04ac0b38085009a00741d3859300ae017c88e8dd30782204c43089d3152d017e54a8d0f1575015e63c91c313f1013600681ec806716b480384d9255a22dc1c182710aa500760068167074e162c9938033010a0664143835d27fe4ecc004804500ae01741a0820114260d7402f807f010a080478a878d032204646af8993040235346b38ca9099a108c43d882d009a558c00e419982ce00cc042800d264e0e9c0f1858b06ba01fc9d981c300ae01741e6826100be06ac1008f150c2218d4116413980ba41b2097c6e10d9e045202fc9cb023500ce00693270b16169c02f803304e215445c485b080bf0034993802502ce0e9c0f1953d25ae017c1348287104e017413f8b7b075a0d7408a8e47035e23b41a68343002e2c82071c1ab0331017e1d3953d0b164f1c96b85a7001a4c9c012816703c6098412e83f706f60f34071857500ba3b94281855512020d7403f834908ca13c47898da8804b003402f8025025e268c993807700ba29dc13f412f82ce0d7c4e583a72212049e042808d82561e1c09c4025804a00340b3805f06be272c4ca83a72212023408d41038b4e040c2c991510215046e042812b0f0e0802046d16b0b4e023499f8a770a9d02362d3858b01920fac82c95590f0a004c7684025801a059c02f835f139626541d3910922d607bc2c5812f02360fac7fb840908a642945ff80250b4e109c27e8575024e3ce4a9e808d07ee066655a8114824f0b8c08ec003022a137c520402586be272c042812b0f0e04740128e430bf6375a08dc12f001a059c02f835f13960e9c88481ef024e17dc2dc860d0c2e1094042812b004b164c4928e4317fe2c9c22885d71ad230e46eb811b004904e65e381191ad1049e097800d02ce017c1af89950b1604e42d38427033227744cc812701e906662d3858b0e7613f42c792070aea014423f8912827345ac0958f2f0b2600244b9873b0b1e06448038888825f00340b3805f06be272c4ca916b025e04e431b819e827304bc1af89cb22d618340cf412f874e0fac93f86aa80bf003402f8dd90c2e18340b38cb880bf37642e0899523f20fac2c5922d22f245ac006805f01921e8c30589b9025e3444095412f8aaa27c40428bfd087a139a02fcdd90b823e148fc916b001a059c1d381e300be0d7403f94930c5a04e4a9e87ad043e1f4a02fc9a323f2015c7bb400d83c60f24006899500be47e46ec83eb025e268c95c82670c12184c064412f80be) (ReplayFast.packedGroup 6 0xed41c5833714160f5a06ac03b0022035400387ef1422286c5178a1d144e19541c88ed6815f009431a803b09e202140c28281015e49d45f685b10aee064c54b8abb1572287c55883970299064e16080070d220ab451840af89e20614140808503261e3401286350d7605bc095811900220b04349861125fa3f841ef83e325a21c2c1a78381015e096c63a8c7118e60a0c63042818b16059c0b785b0830b00ec04281930f1a1d3c2788635204e04340c284f10b1616c42cc83b3007615ac08681db04d21fbc7ac86550d2204b41408aa883b70e2c4724185865606141348b1d066e2aa20c9c6350f5a0cacac78711004a13c401d819305fa0ecc042859d021a0e2c0ed8e8907ae4cec54e42fd89e2021417e816f04550bf631a803b09e2059c00882c10fde1a4432a82ad26aa483455342ada41a28720c9c0250076064c0428b0315522aec94d8167102a4d445184193879e18d43d6832b2b1e1c44278856b007605a40428b0315523d9c2cf838b1f1a23942d8881504d215c447a87ef0caa0ab2012c4f10ad600ec012858b02ce0cbc2d880850ae216640b783b3021a0e2c0c98aa9066e3e34472881504d223d43f7865505021d3cac78711055b1eec2bf857b0006576c577428183b2068454a927115dd064e012816709e2162c2d8816f00760cbc042810d07160ecc2cc81db153a0464ab088df1d860cac134819314d5076e3af82ac821b2c0c88e8aa6804b009431a803b09e205a400885b70582001c06a87ef0d2228c45178a1d14364c8c9068655102a021447a8ca10ffa289a012c025050200ec2788085000604340b48ca103b615fc17e8011000e03543f78a1b144e28446d84281804a18d42788280855b0cdc092428182d2000c84a82c12566076a012c025012618d4278832724ea13a42b88f2b1f2204ac5c98037010a05a408c80110d260f7ca8c8a11292622d447740258c6a13c421f803b05020ab4001810d212a0dd41bb857f04d20044042802529d6469a156c32702550a0631a84f1087e0f8435d836b010a0ddc2c392750806101c202857102d20464008869307be0b04a8c834120da2844a0f82ad045e33fc68582811a2d0dde01d8003021a42540ed875f06ea09a40088b1d00490dd631a84f1087e0f8401d87ef1eb23ad49118e6886d72564278832f0b16328404080d502d10d762788338869f46ac45a843e86931a9c78343458ce606ba09cc635007613c41f08467256e017409c85c30de21e5c413921924ea15c479543418c6a13c47ba8f5886733d9c19742f980223d9a10ec6f105821b6c17c821d199a54f218fc5f11f7642d492a909d0972422a176c635071613c43db87b90e2219549c786f106561a4445442a18b0a135a11cc2270471067e73c819f1ccd00960128a5484731d1406241558f0e18443c1870b063d035e19c8223003100d624d8f268033035c00b8019144a00d45de8711000e162499b80c52162201c405881310964fac463800715c200448498a4105422a2201ac07d15c5006606b8a250006169400b84db155e0e240aa8ae100762b8c76a8019120a20544318a5b239e46549f5923d1f3e23dc348874f05da044411c832b04d23d6454e867714e6127414f8323006905560018a25155e1e3c2c083c128860cf40aa8a8881af136c2c5832f01ad0cf61e08aaf15c62b841c58351299a485c1028ada81af059c557808501ae545c40d890b232e2b8206bc017007602146e9881310c22b8c06b91da802f032c00b84db067a468c572433d8196000c00b84db07820cf4512858110420214227953515b63e4c544433d8196000c00b858909b60d041e085a524d24e5440a8ae111361f2c8fc91f715122b6c388857901e212145bc4155876a0d448be93710b02021456d8ef30e7e251208ec17302d1032e19e8002802f000c19e84db023a04545718a25002e032c0818ae5000e16a4570934d17da2b6a08ec4db0b160d04001833d02aa059c0818bc52a2e204c43091db069a04720aac003067a2b8c00b81670205005e32d857f071655941d988ff002e21ac36391db295605545724341865e021219ec4df02290cee8e68fb9163a05ba06bc0d714810ce61118ae4866318247f7431d9a4e2fbc21e8d2e804311ec23e80510856008216ec00723cd0abe16e8b0084430a141e28ee9187d00be3be82af0b0e18fc275832f090607bc8dd9541010a04ac2b885a920fa3cac99f860d0442139c6da93e5104a00ba189c63f09d6400ca1083130806555a189d003061f059c5b7430180fe118c31682ff938e5502121ca49147629341218a4285f703bc52142f9a0ee0a52172d52d266e02d216fd50f06a60d3455b42dd945a01f457f42d9810a01cc17d42c180221be211ed01b0df105b61fe8ada8263162c2c395b480df01bc74a8e6b022639ac04fc9670b4e08f45a0800b00123d34ac285b9081a146404f41138b0e179ca958f550b4e00242098393093e16c2037c06f18a5020e2c3849f125901c63c8816c80df0b04037807108963a0c04185a71e7e379c089823d168234e40058009026256142d78f5b1af108f628d8f708227169c298844b1d0601cc2c3849f09de15d42a281150a8e3acc3108d79008604c437e8d391e863a72041c8bb1bce17ec87789672b26406c6bc84ad19e63a6c64b823d0106044a144c42f085a16e414442c18c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac03f814082d702547aa8431218a0a6a09cc025012a07b2074c09501d2162c2d8813915c2009404a853102d62b840c88531004a064ca95913b0f4a148c78490ef12b1064e012807f012a009414f41918a6200940c382890322025401288cc8323009403f8531030e0254a9594ef092204644834187804a02540b5c3f103d903a60748168829b2b6c8e48ae2828f051c9ca8ba8828f4e549658bc8826f0cf457240f9812a13ca04fc419049902560c3809f028e025427880f9017613c479f86ef0c4903e6278893081bb2fcc131920506f202cca9e409f813e010406e409f89de13c404f8967028e417c34040dd813e051c147409f89de13c406e8b41007a13bc27880dd168205a40a382b503e2027c13f84fd2a7606f482c8fd90dda3f1206ec5ad02d2162c27884ef012a05447a18f711f0e4e8427e80f90aea16e4456890f1082004c0f4915101ba41341c0412581b60e74aca80850256046409b409589de000c0c380950366064c0928a671f323b1c53f412589de000c0c380950366064c5b2816b09e2136c0d88125032a05340018b0b25260d0c0c883a314d104962778003030e02540d98193036216940b5858b09e2136c01d8fb5018a0d449ca8387024a4204042874f022226044238e6707fa29d40f08ada836313bc0018187012a06cc26d81b1247a00ec4098207018a21848dc41b3830a2aea0c9c19322d6025427784db03623e645818a7f10262184490826c836348f44098861102a23d404a84ef0006136c0ca913f23b615fc3a7832b06a24c6c10387110f51064e0b583a722d602540c38b6509de000c27884db1f7247342d28185071619640e7819103c20cf40c992270b224ca20c9c00312ca22bc56d41918b4a47341c58659039e000c0c88fb5032625944578a748327489c2c88a6883230d441b98230830b136c53681e1155d05360a68a4e82d7061c0b4414d83c2296a0a3c4f100fd05061f0816b087d04e62d3808480c301fc0a0813912460184498902507ce23c479f90bb0cf2491c0f182670a5a256a0a0c0bb0f4606a48628930827301fc05d40d990f2036481041339b9e37cc0dd8c2e8263020473840ffa432488c3c140e7898e334a051c4c3099a3352035c4f10b5216c47b380a30b5224644c1802509e200447c0817302ce1a9436e80cd01ce541c4c485b100d604cc33a8cf7239a00149ac817681cf059c2d48919142216a448c81670102028c012869502e603fc5b540a38b5213c411585a9014618c40998919004a13c40088f8102ce16c42c3813101ce211411c41318b0e04c48b1906d23fe00f4501413389e20cbc7b38bcb1f0104b67da91cd2596228a051c4f10df6004441b402589e218d401285a901b60ae447e8bed00d60be43f7406ba5a212c495b4025804a028c4f0806a814700441ac87ef271e17ac349406b804a13c42b5806b19422fb419682330ae205a4051938f2b1e4ba4185830510be04b40a89386814713c45f68169014600949138ca1010a08cc1968635007604e441480cd02820e9c93f81fb199a54f40a3819110ee1d3c3cf8d8d03ce09a418a814d1b6a0cec0fe8cbf026606ca0a6c31b062e0e020a3c169074e18d427881fb199a54f401287ad219e051c10683071ffe256422b8db51ab206c40fe41478c6a03342788341087e411c6da8d5b0d3a1b846ac81c91f7200640618a34828300ec14686b90fdd04e62788bed02d2028c913857104663284196863500763d64378812d028e00341a4813902824b44666825116e6383c831953c828f0a3493f821d03f5050631a803b09e20f24006834925a212a4264894904cd04b627886350de23d643b8885f25a21dac325834f051a0f24133904f129103561e083351ba503463e68f2f00ce0ca2035c4f100d60a0450f406b804a18d4278806b064e49d404281690db60344577902d0766068454a874f06ae1eb2068c03b064e021427880d115da2b8c532902d256a2a4c2b98a7c81a349d42cc8327010a18d427880d10d223d6437882690caa25449c9958f10c61c440e040d1876a0ccc3e7406b8c6a00ec278800301aa01ac13487ef1eb2195434880d1145e289c09695cb065620fc50d40d180760504278858b065e16c4042859901a20ed485482ec81ab000c2788a310b160cbc06a808480d705a401d8003028213c42c5832f00d602120a0c57f0af22bb206acae5253a2bba035c003007601ac068caed015f4a74571406ba7263b6417640258c6a00ec2788025015e0c9c1978ca10aee162c06a806b0caa1fbc378869101a2287c5188a2f143a289419b838b0e41034613483270006050454b80d1155105061348ca10076050455c8aed075e20f20a0c269064e000c2d3856b072e421c331880710123b04446886325b62aec5578a550776168423a82870fa24bc451d8a6d0e9e0a6411f406b815e0c9c2788ca1065e15dc2c580d50006009401d814d028201ac0778ab115da2bbc19b8a0482834c14553406b89e202bc1978577004a00ec193858b0006328406a814d028e202c4018635030a2ae4571833708ea1cb41fd814100d60f820c2c4f1015e0cbc2bb802500760c9c2c58003194203540a681471012218c40393550e224e3cac7818515762ac455785a108ea2164285872c830b0cac1cb80af004a459c1d783d304d21fbc4d59508829b287c5188a2f143a) (ReplayFast.packedGroup 6 0x5a40ab825701c504be143810da13e05d202cc091006e0f9c195807f04d2161c8dd832f0b5202140b48059050e1ac40068ee102de076c0864059806e01fc8dd857101220f9c0b48595116a007c14b92e5003101367958167276900de0b88037003e0134048807f209e01dc45a840504c2016441489a1030e021409781811ab5061e2c3832e825f0984042812f03030afc97e412f825e35620b8c07f003e0244026846682db370c2618dca809b02440ce804c812313ac03f404d812201340b682612af6183c1e48cbc82db4f1c4278571014f46ec03f409180fe178c7a391ba809b20a44d0804c80d324e46ad403184c20f2412f837f03d23be44b54021887e13ac340401f804201a420280310122029c00f84eb0b0e05b4028820d08f612e40ff864b1fba100c0b88297039213ac0c08f25060e141c16781871a6a04543d386cf0d8e071c62c41819fba07b20b8c4eb23761f3410e416d804201a47ee80310122029c00f84eb0c362ffc10b802100d200c404880a71fba007c30d816d02e21a0c14b8d8682e313ac0b8816882db008401884eb02da044a0b8c1ed074e4a320b6c0691fba00840188091014e007c30d8bff0852101c30b84030b0e1a1c0b483a72a7a05b40be949f0f4a0d920b6c01b03ca08d484b88d9058e095406640a78c1a11547958fcb08f626e483e409180620084275809108aa080a048c031004201a420280a5084a186c04840a58b0e014423d89c481230084012820700d23f7400f8bff06ca100c2028031230a1d0c20384eb0b0e0244981903f02da10a405240918042009410380691fba007c5ff836306ca0a8c2018405006246143a18407094a19cc30b8429014e006c74b82a712d60df40668090814f2ffc1b280a5941a05a2034c02100623cac030c571237500c64e08021006206040b880a509d6018414683e1080a12cc41486f080c300c40c08171014a008427583e1080a12cc37a88292172029a018c02109d605c400f80a5030200c41f084a719ba161c0f687f500d242e40308fb327b205a20f6c29703d900c62758457006207ea0c0c9c1030108765ff821787ce07b2103c4eb00d60b040088613127a36f20c0c01f004246ec3e684a282e3029401084eb0b0e10c422a818102e1077613c80c4839b161c028922f0c7106060b3832f18ed05c601084550c1a029400f84eb0b0e05c40288eb90cce0a5c0c087cd237506062188d8682e3115427580ab8bc65502052c02109d60294055860d05fd02ae4e080a5004213ac1f040a59fba007c01084550b0e02ac05284a700c21fd46d7401f8042161c0e68407213e077425380a5003e01862d384272235007e0e6909f03ba08440c08021040e05c400f90a5059a2ddc20384052426085c04c8ffb00c217348ef835b2ad240640674217814a4b5c21492d907be05a2106c58700a2271c15841dd839a00841038fdd242613ac089925518350736010820709d60734214909907c1073601084eb03ba081c02885ef1f964a940e641dd8b0e0772103c4eb0b0e183422a85e900a2077623d854b1d7105c60b88020831f086410b8fca82e32e3c27583e1242610142038c0f213a490c089d303237502660288bcf031d01be04a82c080c34b5c0b4402180fe008405d80211e7e54ac218860d0b4e02642f4806f012a18fc6c3809500c1026693a863a80df008403792472a8101be2188f3f1b0d00860898fdd1e7e36bc010849f0bb60e4c7ee90ef010a01cc04c40218042161c03781710bea427498185b082e33f7479f8dae80df3f7479f92551b5d008601084ab1e7e3f740b8402180421b247ee83fb00de0254145811480433cfc7ee80210b76102c2fa8c01040e077475a8114840f406c309809521b2020c35782270d2a036c0754021a0a6002400a901b0b4e104c01088da83ff17b473441ed83ba04520b8d50b02e2384a0eeca791802305c3678c06839b209c1f041c9839254846cb81cb039a30920e4c1c91806365c0ea8d9e8393077461981c9183907760e39424838311a40ee41bd87320d6c1e182a30ee647cc44b82db24b506ce85189fe8363027464d41938686157a0c3cd1714c253120b8cc23089638220b6c5871e5e014400a847b269105ae2e18f2e829338440a48e1e8053000c5258a15005229320aec5c928b1051e2de93e081e7114c8b440e9827a0db40794019812a0064074413986964a22074c16b028e04e4035809501d2161c201832f02d200440429395178205744bb816c82bb2c345e08171170d051e04a81870033162c1978085028e00640ae414782ce04e403580e9228a051a0c3c13902d6023e04a858724ea023c19785711e56544441391fe82db424c5cb416b82ba025400cc0191d11057609c806b15c904e607481390b4e49d404a8ca1044a16c42c5882103da05740a08f55218a4fd414e816d000505763c7805d20ae0af209cc1392a56025403f829e8273025409c82c12036233209cc09501d21e3c0b481391e12406c1f8842f085a44ec11e82410de2004c2e189db1fc6451414492af0c8904e604a88cc81d32b84074814301ae061c012803b010a025409c822513122b9456d894f15c504e6570802501d2050c06b803b010a02542b5858517da463c2cc815d15ca17742c28ae515c6290408c83c1068e54dc0ff8a8881af009404a8ca101b60c9c11280d70272)) (q (ReplayFast.packedGroup 6 0x3a9c75286fd1e7e010c6f540ad9eaa54ac0048ca129dd013e02780ac81b34f944388422815b131409040a58a8a3cc204cc5371afd023650e808b154d01be1a9833f165d01b681c8de48093019c7df4045810a106400c402783f20312010c00f028e16f401080270d8a484c21f4027804e003c0a38c2a804f00840078295052e093c124805707424b12010c00f028e16f40108295052e009c84e818f24aa044a017c8e70119009e0f18bff02d20e9c9584021801e051c60d401f815a0832007c049005e007c27581c1087e179c010800f022a01b4037869701323c3c9b28027008a0d8c7118939289a03aa04cc021022a0124007809904fa029204cc0991c3102ae0888fd2813300bc00f804909d610fc4dc862d004207042f38961001e0a5414b8bcf041a095c0bf821b01b2026419581ab069a0d1c8488a8281330124275802f003e10fc31681c10bce00840078297041a02b408a900300de01b404c80a582de46ea04cca29117d01be010811500de00bc00f804909d610fc4b0800f0b0e2aec577827d069a029431680990662068c0558297015a258c51840ab80de00840078abb022a09f470c4099805e007c02484eb087e029431689b900de003c55d834d004204544b08aef0382101c2f38bcf01320a5c5339457152a1f2c2da8b02814b008408a800f00de2aec13e802f003e012403684eb1e1e01147018e1709863822036c06f00da2b92037c701009101b60108115001e2abc00f85a5209221844098ec12a2e4fac8ca8cc701090086017801f0042018604a829e804302542c3832f003e00944c4800f00420146473836302350086012802f003e025421f862b0382179c0528961001e00843868dc924ea02540b4900707461b6c7f44021a4ea00bc00f80950382101c4e1800f004a1d341b28989087e18ac3c185e7014a129c1a2808502d2080436d81ad051a363a007c02f003e161c010804909d607042f3800f003200944c4862b002219cc0528051065e24f404286f70f06059c066864f00de04ac3aa90930736369a007c061009200bc00f84eb0382101c01085e712c2059c03689b90c5a003c055812b01c602044ac40e386b64cca055c3c301c654641cc82a30155038e1ac83c302ce270c040874b0b261ea479e83171b1e0f94055cfeb26020a42036c049003e00bc01084eb12c207042038061237616a40b3806d02561df47788313177a4ef43aa930280db07042f3863915ba4d94036877d010a02462b081191af901b64e184a280c3012402cc4eb030d015608a87fb1fa62bba024c073005e315a010c02f003e0082022d07b004f00bc0488027052a0a5c0228049080a015414a83c9052e18e43058f5f00af00340b4405597fe3b848524049805e007c27581c0808b13ac017801f04a6069c5e78051080a0702013c0e3012213ac017801f0906011402c8049034e069402a93650e5e41f42028c09004e365c0e5806d00c1009e0e381d11b5a009c6cc405588d6429c0e440498792303c6c7914f04be17a430584a8808b00bc275804513ee0164071801f09060154024810d037e05b2024c1330092018202ac1d102660154055404580b20244017801f12c213ac241805726ca3dac00a8009008a041c3a6893900c337cc0308df4820f0a8c9ea94f50746041a02bc05901c600bc00f84eb090624e47028049022a1adc0eb8c4900ae3872071c091005e007c27580e3021a3c3c574874d208a04b409789f7189230843979500825f130c3638c1e825b30a40e281d30372302c62c872f183104361a68353174d038e0178c3a81230164048829711ce13ac017801f01c630bc7168e35022a1b0c35f8e311c66086418c8d9b036a373a071c8e7005e30ec47384eb090601240718e3f021a1e6c66d8121084217dc30185310f12394a086c8e701220a5c14a81e3005e094412a85cb04320b2a071c04911ce13ac24180571c8101564fb82f300da015460840ab986e07540e381bb1c96368c3978dd48123239c275802f0122045402c86b7015627dc397869a81571b1c72a409189d600bc00f8483183a37cc6fa804900b2018602b8dfc80b313ac00f802f1e1d00de1a6835315f100be02c802f010a4ffc7128037207601fc03580250032024400f8061227a01be370869d098a01a473b406180fe00bc030806f02d200bc8a2805900fe0184037801f012200dc81d802500320214ac0812d19d10186048819d01c500be02c807f006e024400f8587005e119c5948403080a04549ff903b209e38941fc810d02d204bc7c08149052201841f38bcf00a205d4055861c829308dc67a412fab3a16c2086c587010a059c14a89391ab60524ace945c80c32ca4233829507ce01843d7831f02e902ae1388fe680d33ed43a98fb8805f06740488203015600dc02c8fc9005e4ed4148806902ce053c80789391aad00be0ce8091015a0c040b4802f062501a67e48037003e02149da829102ce01a2055c19d012202aa071c0250c5618c40e640a785c21d3202cc5a7014d00de0488587065e00da026c091033a038c4274037806e01fc0488059033a01340718061109d038e2909540809b067401b807f050a01840264059806e016403f8091003e119c594904f01c60a1408640e3803e00dc02c93ff1c4a024403f84671652413c0978077080a161c14b817503c64294925909d2336) (q (ReplayFast.packedGroup 6 0x48940a5400b800a0a1c01780150082162c4c1809507464ecc005801b009704a401bcfbf27ad006e15183a3000a3d440a5400b87462fac00580f7006e3fa405988c30899002e005801b0b890116012835d005e005400980051df6092c1288b731f66052c0b58045058e0d92022c025000a260c04a8fc115ba124a00ac005079200ba009c01306ba02b2009c041000a004c14393ed001200541ae8b731c4a00940208095087e280c37292af06ca039a009c01506ba00940208005130602548648045005e012c5b98e2513aa004c21f89d10dba4fb40b6404b812a08ac002802f034a1a8c04280411306052c2498beb113e05544e891f706ca4fb4957804a802701040048051000a00941ae802f034a00540098085130602545b98e2523ca207c31886dd05de3e148558d870a7d014604a85be805f02140028983005d0116002926d012a1bdc864800906ba0094020858b0ad6011450181a5289a097c1bc81eb05765372026cb730922475c7df80dc808b00144c18050808301a40428005018e01040ba914513060254115856b0ae20114aed804b9c3203140b782770a7d0116002807f255a0182020c175000a031c04a80450ae218a42d3804d00961f340208daf27fe38940114041808a012c2d38571228a0102031d00712b10106042806300460104122806a80c70214002898321de091429f404b809a01142d3809500c610fc9ff8e25087e012c744404d808a169c0428005018e02542b886290ade018c8a2858b00321b9402686eb008612e47a395db09d218ac0a98ffd035e0364053807305563d4403e81b500d5029e04a836311ce028a03eccc11bb901ce4628dac80c702541158073012a4c0c7d980630b4e2dcc0428005018e15c43148f4704b2092c860825104aa3bec8a2843f0bce3f1c0a9838102f201840128403054e3f6c053820080e7001412882551df64ae404a86eb24ea169c5b9834f087e564c01282a7266501ae00289830a7d00ee04a800305be322a01bc58b02f9001600c8005007605a40399145013e030c0358025006e01f2061ca4d160629fc55d893b0e2500de01b950e80e700ec0398a4d00e600ec1368073013e0094002950f00f902764618d5a80e701cc035809f004a00ec002803700fb001400c807d1d8629b203ec09f0032009476183d514f621849ca91db010a065c53e4073813e009401d800500323ee449d803700e6030c55d4073800a03348b5828d199d01ae04f802500760014066809519e20ce47dc89291f6901a62d38045812a08aa01dc0051ece02548c74005807616a493a803b00d6006404a8223000a021448d8214800b006401d806b044601fc0b981670022033404a8ca11f1e4b3402291cd000a479a01dc03b00d2059c04a8ca100320c9c039923500fa2c0c7cc8fed15dd01f691e807d103629f4485913680e73ee48e6807d23cd01a60b380d7012a328400880cd003245aca969287032e4b3432a807f044608a40018475008a479c2c0910d242101165ef8cdf00e60aca01dc045250e19940b3858905ca0e7ca96803b22d600440668019012a0214114800302e2479c034809d1926326426281090c2e32420b8cccb18ca42b41359230808b02140b38011019a011403f93ff004a38940b8808f055e04649ca8fb9195901160428167002203340ba8171008a023c15793951f7233da022c095002205d4042804502fe310ca95823c82ff01cc16c8a4d1f6e03520bac02500f5014e0298e88811f100c0474171810a2dbc84991d08187168c76483db1f723ed41028fb5018608c2017c363005d05b695783650bfa1d34013416baa7a0ad41b287d6829301ec0128098817729d413a8ab080f701ec05d814902af067c7cd8070829302ec03d8680817702ec877807081f3045449c822d09c902ee03f807b01f204cc2d385870b6201c405d85472199051e0cc8a3a826713cc0a0409f80fe03e203dc07b010a01fc30f8c5700e6027c52040f9812a010a03dc07f008603e403f8043012a045403d80db001e208c4918ea0825f13ac01041218b12169c0f78121025e016451891f71f0a17ac34486490aea13d427e8aef15ca000c08a956f0b46250a097c121079e05a4096c3ab23ee3e1409690051e8654f2096c5a70b1216c47c283ab09e601c410584af0a8e54f4820893082430254410411b88ea1fe2036c59f023203bc2be89fd06ce01b44de87931dd5044e5a6834d1759043608c819a81bf04ac06f9390820f0b4c2d940e78e9a028e00c80e71c5a028c71f40e78f36039c71a40eb8a9a402206ccaa31889014e6bf80231cf2014c03880e308c6399c77d92e50032005c24191bb2a8215c42d483311e563a8492685ff01b236d2071c07100462ca445a804b804601c46bf8e9919ee012c9728e79003217e400b84830241008e01180ad9cf635fa011c07108b6017422b845d00b219dc80981fb2132209c74c802316c6410c7448e671b6a326c6f58017091a17ec0db86bb0ba9026600b8e88810705ac007407180fe01060208043853e22e405688d718ad010602180bb1afe25647a180410176025462b8ea51d32110c0398e79022a487c74f86bd1d42360c279901b1bd6020c29880711d4d010e04a8043082e24c44ac9333008253bcaac808501323a9c3d0863e808739e4a958531012a18fc3c78c571afe4ccc03987a10f46) (ReplayFast.packedGroup 6 0x26002801b002a006400485a7003b021488e8aa4802b00642d38085002a2f5a00dc0190b4e24a200ac019002a00242d380850b521d3c3a9801b0f9a0c940888e9705520c841e480bd1f6a21ca00dc01b022200647e980190b4e02143a980090b52155a00dc0190b4e02143a9874f0036005400485a9003a008406780bd1f6a007c29b8ce4804342cc3a6401f8b52033c05e8fb5195d00763a780150b4e0804042401b8b4e2dcc0564019803216a4004801b06a2044a00dc0190b5200245d6835316710066723801582d200542d680138b4e004c03840158032005400485a7010a16a42d68005003e0d941b1801d07460a8c01192bb003600840b1812f0a7d008e091802708ce41e498a4021a2860ad4347401f800a002483d801923ee17ac1d580050b5a00242d380850b52007c1b286c50e563bec4d1904f1206009c726826103f603e404e401fa3ee16b400c80150012169c042857107d64aec2ca81f105aa10dc7fa8fbd24023cbc98a4019803200142d6801d8b4e04ac18683030612044400a8009010a16a4481904b0486008400b8d128033006427585690ae212e425a8015200e256400dce890aca038a00cc5ad000a169c04280172241005600285ad002a15c42b781692bb6026200ac07f0b5a006c1f08019002a100c038401b8b5a00242d385a900362fac002900e8037169c0428009003200142b4856f003618347fb8f690a49006e37081c1002e100c31f40198b5a00542d3812b06120c0c18880190036169c30680d0803725842d680428033169c00c801d080643bc00d4019803a169c2b7801925d23efc033801a803b169c2b4856f0a4e012406440198032006e2d6843e8033169c24885f10822114c00ace89000a005a004c009002a006400f85ad00f6497c0a44019802a00242d385710ad215bc30684312a561154797802508b2149403387a3003a0b8c7c88016802b00242d3801500f6006430684310f46115479780670035006600480150ae215a400c80a5086a1e7c02e93328033002400c801f8046169c48140198f5a00542d380850b5a00241f080190922019c92b951b0106125a00cc5a70159005603d8009002a169c04281910b5a006430684551e5e019c03185710ad212dc04c401b8b4e02140c885ad0ae215a400e82e3096e005a00cc0090b4e02143d787a501d655aa00ac5ad0b4e3c242188b93178500262d68009003200242d38085262a00243d08053266500260b485a71206005403d80250b4e04ac248801b0012280c21f84050c5a00bc3d1803125ae007c3938fbc806300942d384910b5242ac14b811502de051c13e8d8f2a2a5312017c5a90ade1c3c007801f028d002627580092a361e9418887ae803701ec2d68468802b16b400a85a71206169c095823323f215bc9388569003614a42d6846f199239c200dc02512c2005c2b792710b4e04ac24895150036169c04285ad0d0a50ac6e881fc80370094119856f24e2169c0428309060616b40a8846f070226e40f581e7052a2c4c0fe4019887e038c74440158b4e004e65b80428013117c7b64005802a0c9c004800502ea260c042812b0f0e0242004c17500120044849801300120054a96830e802b00240b3801302ea004400c90930102284400a868f16d5005600d80130012059c0088019212628440408175002a03142c494a31a2a31b40fb8d0c80330054002800902ce004c0ba8019005e320c0048bbd000a059c00981750022006404a8361006a041c16a86a721921be402d807f259a088c3078dc5063a0bec50a402f811a168c7c68815101223d407d401580360014004816702ea005200dc00500120f140b38011016a56d40f18c8505a20b1430a8fb304b9005664282d104420d82009c0050012059c04f808f02ea004c4c182af0012025465080850ad60044002898302324e546bf8a4d025612444819093007e25b2009c009012a00440028c83250e2ef47c987290ce219942e783611052432489886f920ba00c2005d367266500260b48041001601fc2c580130012025415281c1065e0fc2009c00b00fe010400c809502823d5410f400b802600540054013804a006c1b1836505460e8c0028013050e002c020858b06ba3cbc798896b006e3a5a013c58b004d006e0058025012a006c19c800507921fd40178b730a6a31f4319402f8fea00141e4898302963f0430b8492804f01749d9401b804a239c002898306ba049a009c00b0026005603384270159004e00580050b160254197854080170094002835d002a004c017800b06ca0e8c013801b163e1b9a013c3a30b162c7c0be401b804a002c1b283a3000a0d7400a802f0b16004c9d9809500822c7c059803d0381002e002809500164324012835d005e00540098041004e006c022800d0e9a012c1d5832309220134094818b0d465414028868d0bda00ea025c005002a00bc00d8045001a0214020858b009655aa022c3a3217a43743344027800a025400590c9004a0d74017898317d6407c249802707463b8496e4027804a00144c1835d012a002c864901f23ee124c3c18beb005e00540098041001a1d340c680ff0dee01147e0825b1eca054c0134051aa0a009a022c58b000a2dcc0948fbf1e7a207c9eb400b804a0d740178015002600144c18095008a002c1b2874d01461b94129801b02aa124403b843e8037)))) (q (q (ReplayFast.packedGroup 6 0x3477094c6808f073c7624045800a045456d8ae3153a296c2bd82b6807b2bbc01b8019079e005401e8a67204e001408a801902864e0c0908b02807b00dc5779003160600641e78015239234945808a9526b6003c5264037800a021400c8115007a167488e8045006e2a740868a5b15b640b47708a88808b001431780848087409c00c403d810a001400c81152a2e204c4309049149900de0028085046e0ccc8e7401b800e46ea00cc007006e46ec042801900362abc20c807121de39e201bc059000a006400d8037157604540228aae806f006400d8a3b001e16f42e492d48037002c00d81730d2a059c7c78777010a003c01e8a4b142a04640368d7f148600dc65b902f00421a0201ec00b00361a543bb803c8037002c00d8ae1000a0454005801b16021a5c8e7890b10360f0493491c5007f021401cc1110085006e01c8085272a006a01cc0050071006e002801b0073016408a86210016011a00dc08502ce28c408c806d15de00445818805006e2a541cc82a306aa453440088bd149900460368aef177a3e4c3888a9501da004200cc01b007200fc0248aa90a3e059c518811707722b942d193a50032205407680ef152a2bbc7c984fd05422c0a024c04900b2147a024c005000e002c31f81150c421a542c385b1009201c421a93e30a9243340644049810a04ac08c8d76807f002c580800700162a9417b91bb000e002c34a874f07723dfc3488ae10b464e9440c88170fda229c01f80850eea00f60078a488073006c55d8039156e1c040928aae8073001401c8085152e1d5c19f83b9022a52fc4bb94b32246205c55880e509ea1fac0c487988073001c00d8abb01b6012455784eb23462ae455b8a9702d2168c0258ab108064f0401e898111b63ccc3b387031b42053c01c404b9f1a205447a80192736039496b8a548093006c55d80db156e001408a8621008f18fc74c404580e204448e2401b800a006c54b8aaf0b420eec08a869727de1f3a00dc005022a002c02282f700350116022811121ae0102022c51f008701640384041800a04548e28a9c807f001408284192306150a01ec987025500ee00281468073161c104403789d6163201ac005013500ce00589ea80631614907402f8b125532013c005052d009600280f88047400c1644021800a18fa00fc005052900661dc8832802b0f041d98aba80274a64ab240118696178408c836701d1002e008800b06b2147a008c01902ce002c1ad801101020d64009803321ca2562009c00700160f8c1f3801900260f1400880db00f646ec012835b06b2007ca4280210aaa037c7ec940b04c23fac78989b90029008600583e70032004c1e2816706b6004404080db00f600941ac81df116e256200fc00b07c60f9c00c8013078a059c1ad80110102036c03d802506b2109c2128959116e3cec1308feb0d5d006600983c501b6002c03d802506b20f9c9938efb03863e8c0f581df04c2498c2aa4013800e01ec8dd816705ba0334005807b004a036c0b3835b0022033c040823714223292008c007001601ec5f680111fbe55643cf84532a8d004600384fd17da1614005835b00f6059c0c19221016e1e7c079400b800e059c009800b002204ac7ec801923764f8c0038bed0b0a39c441c8b490e8d0066003800b17da02540098011025613cc0c180b708c239c200ac4150191002e0058013002a4c9c738401596c6002e00a818302ce002a00ac167002a4fd40098f3900e10056009807127c639c2009c0130ee61eb402f8167000a00540de807f0c76183482c8130802b004c3b987ad002a060c00c856b0dda10c4738401980261dcc3d68015030611947384015800a155433b84590351004e009801196c6059c999801126cd004e4818e710922059c1328089017100460038bed00fe4ffc2328b91281900268dd8070800f169c04280052ad600240b385ad022a00442d3856f092204ac003801f097e2b84516801307820354575874f00321d1c54895350b02000c0c484e121de0852003c1110012059c2d681150022374c40a881b11ea242c003801523223f4c51295791d11001e00885a70012374c40b88a71006205444d83c102560d645b984910222059c2d68599177a523c3e587111f7a284400384f70342011c28a8d310276328c29d875b0af2013c22340078012523c1cf8167022a00442d487fb144e035403d80070e9e3d1408740158f1e00240b380110b5228bc003801300f6005402a401f802216a49ca8556803747145704015801215bc0c481831afd004e4a7838c8023005408a80950026005408a85a90012059c51880110b4e021408c8025160201b4577808f000616048a48a952126034a00ac5a900362c0403d80090b4e16a45728085023216b46bf8b7300362c040b38a310b32060c00a8aef0afa03bc0ac8d3119462c0c2608bbd0e222de200dc00902ce006c1f385ad0b4e021408c8d7f0b4e16a45188ae50922007c54a8747069603b468f401f8b4e2dcc0958019086a4b9200ac5a90012523c58185710ade001c1cb8583002a05ec6a493bf10222a5432a871111fe51da00dce1904d21aec00485a900360f0c8498a95003e299c1cd8835149a2c040b382730c4628c453f80ed10a2078c3ae80391a6d007e2d482791499006e2d3851e803300241e185a7184e0bc4151839906aa4af200ac4eb0289) (ReplayFast.packedGroup 6 0xe455395951606009451792271526009e1c28590804b00140078aff00722a9caca8b03076a00240018115028600a41a680008043036c28f4013800a0454004800300264dcc40888ff2aca202443190491495004e0098019800a04540048003145e0bd450a40138032004c0108005022a0024001956511e63b049fc88ff10d6204c1c585791cc24b3ca6f951724f6476c13480850e9e0cac013942314e500860028013022a00240018ae3032a47a48e28a65022e00347708aa6803300841d980188043003c004800315fe036c05780848033001400783cf0012000c08a838b2aca23fc43580192b2a4e0c1ec9049018a00944954019800a045400480032aca23fc435838b298e0f5a009c005022a2c0c009801904fa293200cc005001232cc0014013879e0052007c0050012000c08a80190062004c00280210032002408a878f00061ec40078aef005e03148f48ada805f001401080190f62003c577800906a20454001802f0002289a017c005004200643d8800f15de00bc54f8351022a1ad400d8a74806300140108019005e002408a878f079e000c13d80c500621ec40078a9f01762bbc77083b51516003448f8a268063001408a827d004200641a883cf007e290c00a94cc8043001400c800906a204540018021007e0e2c9849564804b3b840068a148043001400c802f001204543c780030f62003c54f88b321be03141d5836f144d004e009803e80330d440108085003209a498b95168033001408a80191c321e3c0628005022a09f401783510f1e0f3c51c80251266391a010c007005e002427e80210086153c3c0877b155200c4003802109fa0024021854f0f02011a021c005084a183403c81328043010c0108047800a00bc08a800906a22a9c0af88fb110e000c2bf865b00ca1e3c1e78a9d23c60fec05b954701623942010c007000a0024021806509fa16141a88f8f009215d4002800906a21e3c1e78003022a011c0108237009624cc062827b010e3c84581404b800a002400b8003022a196c36086bd15c61b645814021800a00241a8811500063ac432d8ae316064fe4486886b00420f6a023c005008d012600380050012000c08a8e510aea196c5718b030d2e3954023c64d0d5d010e1e7803b800e13f42c281690aea0eac7c28649057500c60028009005e0d44001811500020b5c50e83ed150100be1e7823b010a00ec021803105ce0d440038005008a0ea427e85890f1e00bc7c991770cfe05a41af800d0e52251c11b8e54808b001c1d484fd0b12144c8d485c3128e56ea018c007000a002411d8085008613f401d8589204e15d47c2864900621a22021c00500761ec400783af06a204543c78043018a07d44308813012d010e002803b07521ec400780090006045486b8aef2212010653a824715b500fe0078aec80770014004811500060ec401cc0211d6e2184409803880430014010403794360034534400f8a12003a00fc8d30da1003e0049027001e007c01b835107b621844099517010a000c2bc8039154e1dfc1098691000a001c00488132a2e02141d98003002e158c0a64039a5de2b8a01bc005204e003c00f8021822a09f4525401f800e0014004858b022a0f3c1f5903123ee0f2c1e687111f0a19542f5801f04ea48a4535866d12ee045c0428d7f15a23fc44cc80a926a6032200fc00706a20f6c42e886110ce1d3c40988d50faa545c34880850dae136c197400f801e007c04293951499007e00783cf002a007c0108a4d00120d4400185790b4a435c8de874f004f001400385a50012000c08a8041153a044423a93f9224e154a010c01f204e1c4401090d723ee2a9a010c711204e47dc581401f801e0d4400f8005022a293435a8a34803f409c00783cf149a008400f8ee10075007e1a8878f079e00348cc836502c9003e0029027022a0f3c13e904910c2204c760800f1c32007c010c0270037078c1d38fb10019003e0078aa925de2b92007c005022a435c8b04009801e006c0108009086a019c8299574804300e400d8021006d00e600d807a806f055c340401984f63862007c00f008500260038008801f00641e78015006e2b942d18039000a045400c800f252a299c2d183cf0216043401f4039800a006408a8a95007209ec13a8a67007b003453f40398032121c0c98861010a204c01c8160806f00140078019022a00dc01e83871f061644544403d800a00f4006823700920d0c7e6403da33216445284037800a006494a8037018a4ea458a4037800a045413d916f1f0621844bd889d153a489c570400f80320f3c007804502d1003e0028019008e466408a803d001e296c1758a50801f00140038115003200f401b916f10c23b0494291cf0a06003c4114045800a011c00c83cf008a48a41498237019e385a022c005008e045400c803d006e0f3c02584eb008a031413d83871d7604b409b40458f9603f4a618045000a045434b8f830e420cdc529404b800e41ca023c019079e05a400c804b03c6011c01e92d7074e400c0068fb101ca00141da81150b4a013434b88c7275901362d28fd31dfe045c1c58aa68097011c002803d046e00642d28ec51dfe0e2c80191cc8093001408a85a50d6a3bfc1c28a68808f001400c803d006e0d4419b801b009208dc067804706563b147e98fb5022204d480a8e9118a9012600c83cf02d2)) (q (ReplayFast.packedGroup 6 0x2b942cd8007000a0024001801515ca11d42c281150afe196c3d88a3122ca23cc42c84f52a723a7a00ac007000a006400a800d1efe1a440b381730012000c08a801715c6289432d8afd0c46290200cc00f15c200560038005001a059c7bf8173078e003c004801507320064018801b004900660038005001a00541cc81671efe05cc1e3800f0012000c08a8247003228bc53e910b0452006e14290a31102006a00cc007000a00240018115019600347bf86910d2a1d3c0b3865b003228543118353003d00660038005001a00541cc8009000611d40658f7f0d221a543088173001e04541cb883b11562344114809304d206ca00ac007000a00540068f7f0d22059c34a81730012003c010801d0e22057487b8703294e491411780270b460062013c0050012000c23a80cb000204545498a1b0cb64b0c9aa912f15fa23446dd86230055006634a874f02ce05cc0ec8019010a3e3c50e8805154d00663ca80188043001400686950e9e059c0078a91006200942d181d907360efc6428fc31549007634a816702e600740728021145e2a4c00c865722fe0212010c0050e9e002400181151d52286c2d181d90f2a28743bf8084803b00140048003022a54ec04280190cb615fc96191c711f6221c8f183fb0a5500660048003145e2a4c2c08138802b00340b38173001e2dbc00c8007000a00347bf8399078e00541f48259187e0efc28b816702e6002467b91cd0116479a00ac00d02ce0f1c00483e706aa005400c8221003724dc27f4019800a00340b381730012003c0018115045200948858a2f144e047c50a4015800e00140068f7f0d2a18440b381730012003c00181151fe61acc3278015048e05da00ac3c71ef50036007800115762adc00c800d010a006c00280090006000455c811511e6454c8b28015143d006e002800100122abc00680850b36000c55b8019157215fc23a8103102647b442c84fb003a00140008ab1001200340428119156e000c00c8ab90afe045432d8aaf124e49a490a80c106ce02fc3dc88f911f6200c44391a523c6024c016801b255e1f7c52a8a830e9a21bc4c58401027d00760028009000615fc000859b08ea216427a91ed1562045450f912f1d520fec0729068801b0014004800300022adc00c8ab9155e11d40818115001a287c8978ea907f6000407280b701de2ac2006c0050012000c0008ab700322ae42bf81150cb6003455887150f6623cc409801b0d163a7a00dc001155e168c7c68a0900362a5a006c0050012000c0008ab700322ae42bf81150cb62abc27e85a3003a49fc0068093014246942d5888329922a5a006c005000200240018115255e00341238a6c803b001400084fd0012000c55b8019157215fc08a865b155e040c52a9153072a09bc47c88fb1096221c46a91a523c60f7404983fb255e551c8348a830e9a1c4407282c322e200ac54b919311a100660028007000200242c4871915620064042804509fa05a43df91a118f623aa00cc01900022abc0008a1f000a000438c8ab11f262a0c0048003022a442c8f08a5511662a5a00cc0010e322ac47c98a8320620f2c8f08a96802b00040048003157215fc00a8a83001a3c74536928111e500560028001002a2ac40048003157215fc08a865b255e040400c8815102e23d442a91c70f660d9c1b4871112f22a5c48e82111339006600094bf296e3b845364015800a00240018001157215fc08a865b0e2a3e9c4bb87b315062a5c4798ee1102652dc536400f8002002c0078aba8027442c557400fab2a0082000c3cf0026000443680050002004c3e58015022a2a2c0078aef076a4d5c4308ec126ed003e002801300021f2c00a8a8b06860e1408a80db010a003c9b088e4801f00140008013002a0024001811505d20102000c005001e00645808115079e0074516800900060b7c000401d8032003c580801515d6004c0138a9107da405c00e4019800a003c00a8aeb00260f3c7c98a9100320eac88490df14f624ac3138aa48033003c01c8ae0802b0014009800f079e0454014801515c22b942d287cb15120e140ad8a7300ae001408a800f15c2004c3e58a890012000c52d865f06de45bc5128863106221240f98a40802b00140148009002e003c0018115204e005400c8005000e00a40048017204e00542d180130756000c23a85790b1204543e591f723ba1c443918c7b1b4215d427a803714ce2a5413d80f10eda159a01bd12527f1005600280090026050c1e78015001e000c08a80371602091c3e5803c806f0014009800f0012000c08a93f9121a21ac824935714921f2c0f08036805f00140048003022a03845184029805200bc01f40398026003c01c403f823a004a01cc02500620ea4884402f8026003c1d59109005e00c60028009000604541238a7a805f002400180db253a0212014c013001e2b843e580db151240b40424025800a00240018115145a442c0624019960247a40624013879e278400c8005002600941c581150012000cab288f3102623fc4358029001e41245248005022a0024001956511fe21ac47988130afe0f3c850802f0062565400a93572a6200dc5284031800a045400480032aca23fc435838b263a14e4540402fa752545c0424029800a003c1e7811515d6289c1d9951729be4d5c98e808501762a2c07e8a9e804b004c0078aff15da) (q (ReplayFast.packedGroup 4 0x442c0800f001600343e48115002a0abc86b9395154e0214571819508ea442c9768229100e220490140158016005400b802300622b8200bc02515c1005600880090016000c00a8229016a06c200ac0050012005c0069395010a4a1c00587c9022a008c276826d019e3f4c8e9811100690046002811500160034004800f145e4a1c32a83c1000628947e7887d0046077450a400f800a00240068003022a196c03a857f001e4b0ca5586971449003e0028115001a002c00487c90f620abc03a90d7143a254c40488f501f6220491a400d800a006c00a800d00322c0c0078b0102ce28c40088085003a083c577401d800a001c004800d002a059c518801d152a0e3c0078b01069600645818011010a2ef42c48509137a00cc900811101e900760068015001e2c0400c8b0302ce28c400880850012000c2c0801b1f262bbc00e8353149900765de8711250e00740888c270f021cf43258516803b03bc4de813d06ce20049be93ac80370054006801916062ef4388800f160200240018aa900de0ee408b81671462160432b8a951f262bbc07783712759006600a800d00322bbc0b3800f002a2c049a68a30803300140078015160204543d88009001a000c0b38a3122ca23cc4098ae5003222ac0428805005e3e6404982210fc1006600a800d02ce) (ReplayFast.packedGroup 3 0x2c0008aaf000a00040058115001a00240088ab1001e000c34b8007015615fcaac8ab9008600ea007c00f001600340008f230109004600480030af20004005800f001a3c8c0428aaf000f0014003800d0b4a0024001811508ea1a5c8c880ab120a242441787ed09ea4e2c08d400f800a001c005800d000200240018115001e2ac42bc85a5155e11d48c891c5120a044408b8119105e2a5c04284f52315003e002800717da002c00680010012000c08a800f1572196c2bf8aaf0d2e3f4c0c294ab022e0e441ca8a9715063b8452a400f800a002c0008009000604548fc9187143e004c52a400b800a001c004800302ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32781 : (runProg 6 (evenMask 217) (s32781,get4 s32781 0) p32781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h112 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s32781 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1117,Z4682,Z1117,Z1117⟩,⟨Z1736,Z6794,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3668,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1224 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z1920 u103 103),Z6971,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,(R (R Z7797 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨Z1388,(R (R Z4902 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u109 Z2116 109),Z7175,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z906,Z4314,Z906,Z906⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5611,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2338 45),(R (R Z7387 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4758 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1787,Z6821,Z1787,Z1787⟩,⟨Z2645,Z7678,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3715,Z281,Z281⟩,⟨Z1278,(R (R Z4843 u8 8) u72 72),Z1278,Z1278⟩,⟨Z1953,Z7042,Z1953,Z1953⟩,⟨Z2815,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4001 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5350 u84 84),Z1408,Z1408⟩,⟨Z2180,Z7243,Z2180,Z2180⟩,Z2970⟩,⟨⟨Z960,Z4434,Z960,Z960⟩,⟨(R u93 Z1531 93),Z5713,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),Z7517,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1170,Z1170⟩,⟨Z1825,Z6848,Z1825,Z1825⟩,⟨(R Z2680 u84 84),(R (R Z7711 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1332,(R (R Z4861 u8 8) u72 72),Z1332,Z1332⟩,⟨Z1981,Z7099,Z1981,Z1981⟩,Z2844⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4023 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1424,(R Z5378 u84 84),Z1424,Z1424⟩,⟨(R Z2214 u44 44),(R (R Z7282 u64 64) u128 128),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2992⟩,⟨⟨Z998,Z4519,Z998,Z998⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5822 u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2511 113),Z7567,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,(R (R Z4809 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1857,Z6885,Z1857,Z1857⟩,⟨Z2752,(R (R Z7748 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2036,Z7133,Z2036,Z2036⟩,Z2870⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4143,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5532,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),(R (R Z7346 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3023⟩,⟨⟨Z1065,Z4611,Z1065,Z1065⟩,⟨(R u80 Z1640 80),(R (R Z6741 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2532 49),Z7608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,Z4710,Z1121,Z1121⟩,⟨Z1752,Z6801,Z1752,Z1752⟩,⟨(R u113 Z2602 113),(R (R Z7660 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨Z1931,Z6987,Z1931,Z1931⟩,⟨Z2783,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z508 u76 76),Z3884,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1392,Z5138,Z1392,Z1392⟩,⟨Z2136,(R (R Z7181 u44 44) u108 108),Z2136,Z2136⟩,(R u113 Z2933 113)⟩,⟨⟨Z929,Z4358,Z929,Z929⟩,⟨(R u29 Z1503 29),Z5653,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7495,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R (R Z4762 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1801,Z6825,Z1801,Z1801⟩,⟨Z2659,Z7691,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3721,Z291,Z291⟩,⟨(R u93 Z1292 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,Z7057,Z1960,Z1960⟩,⟨Z2822,Z7833,Z2822,Z2822⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4006 u8 8) u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1412,(R Z5357 u84 84),Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R (R Z7250 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2978⟩,⟨⟨(R Z983 u84 84),Z4458,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1535 93),(R Z5731 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u112 (R u109 Z2411 109) 112),(R (R Z7532 u44 44) u108 108),(R u112 (R u109 Z2411 109) 112),(R u112 (R u109 Z2411 109) 112)⟩,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1175,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1175,Z1175⟩,⟨Z1834,Z6857,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7718,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3800,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1337,(R (R Z4866 u8 8) u72 72),Z1337,Z1337⟩,⟨Z1990,(R (R Z7106 u64 64) u128 128),Z1990,Z1990⟩,Z2852⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4034 u8 8) u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1428,(R Z5405 u84 84),Z1428,Z1428⟩,⟨Z2231,Z7318,Z2231,Z2231⟩,Z2996⟩,⟨⟨Z1002,Z4543,Z1002,Z1002⟩,⟨(R u93 Z1590 93),(R Z5837 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7572,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R (R Z4813 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z1866 u108 108),Z6903,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,(R (R Z7758 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨Z1362,(R (R Z4885 u8 8) u72 72),Z1362,Z1362⟩,⟨(R (R Z2056 u8 8) u48 48),(R (R Z7145 u44 44) u108 108),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,Z2878⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4162,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1469 29),Z5547,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z7351,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3030⟩,⟨⟨(R u93 Z1082 93),(R Z4623 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1654 u128 128),(R (R Z6747 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z1761,Z6807,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3684,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4835 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1943,(R (R Z7002 u44 44) u108 108),Z1943,Z1943⟩,⟨Z2787,Z7808,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z3979 u8 8) u72 72),Z512,Z512⟩,⟨Z1396,(R Z5317 u84 84),Z1396,Z1396⟩,⟨(R Z2158 u44 44),Z7216,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2946⟩,⟨⟨(R Z933 u84 84),Z4374,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1507 29),Z5670,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z7506,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,(R (R Z4767 u8 8) u72 72),Z1149,Z1149⟩,⟨(R Z1814 u103 103),Z6831,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z7699,Z2666,Z2666⟩⟩,⟨⟨(R Z295 u72 72),Z3735,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1316,(R (R Z4852 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1967,(R (R Z7067 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2835,(R (R Z7845 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4011 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R Z5363 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,(R (R Z7265 u44 44) u108 108),Z2189,Z2189⟩,Z2984⟩,⟨⟨Z990,Z4471,Z990,Z990⟩,⟨(R u29 Z1555 29),(R Z5762 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R Z7547 u44 44) u108 108),(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,(R (R Z4800 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1844 u44 44),(R (R Z6863 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2726 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R (R Z4870 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1999,Z7118,Z1999,Z1999⟩,(R Z2861 u64 64)⟩,⟨⟨(R u80 Z709 80),(R (R Z4042 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u12 Z1432 12),Z5454,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2237 u108 108),Z7330,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3004⟩,⟨⟨Z1006,Z4575,Z1006,Z1006⟩,⟨Z1617,(R (R Z6724 u44 44) u108 108),Z1617,Z1617⟩,⟨Z2522,Z7580,Z2522,Z2522⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3633,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1206,(R (R Z4817 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z1870 u108 108),Z6919,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2771,(R (R Z7777 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z475 12),Z3868,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1376,(R (R Z4890 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u112 Z2073 112),(R (R Z7151 u64 64) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4179,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z7369 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3034⟩,⟨⟨Z1096,(R Z4639 u103 103),Z1096,Z1096⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6757 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,(R (R Z4754 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1770,Z6814,Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z264,Z3707,Z264,Z264⟩,⟨Z1254,(R (R Z4839 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1948,(R (R Z7020 u44 44) u108 108),Z1948,Z1948⟩,⟨Z2796,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z3994 u8 8) u72 72),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1404,(R Z5341 u84 84),Z1404,Z1404⟩,⟨Z2170,Z7238,Z2170,Z2170⟩,Z2962⟩,⟨⟨Z942,Z4411,Z942,Z942⟩,⟨(R u93 Z1527 93),Z5708,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z7512,Z2382,Z2382⟩,(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1158,Z1158⟩,⟨Z1819,Z6837,Z1819,Z1819⟩,⟨(R Z2676 u84 84),(R (R Z7705 u44 44) u108 108),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3741,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,(R (R Z4857 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1974,Z7089,Z1974,Z1974⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4015 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1420,(R Z5372 u84 84),Z1420,Z1420⟩,⟨(R Z2210 u44 44),(R (R Z7273 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2988⟩,⟨⟨Z994,Z4502,Z994,Z994⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5775,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R (R Z4804 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1850,Z6870,Z1850,Z1850⟩,⟨Z2743,(R (R Z7734 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z4875 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2003,Z7122,Z2003,Z2003⟩,(R Z2865 u64 64)⟩,⟨⟨(R u15 Z741 15),(R Z4126 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1446,Z5467,Z1446,Z1446⟩,⟨Z2241,Z7341,Z2241,Z2241⟩,Z3011⟩,⟨⟨Z1042,(R Z4591 u103 103),Z1042,Z1042⟩,⟨(R (R Z1630 u16 16) u64 64),Z6736,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3644,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1214,(R (R Z4822 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1894,Z6948,Z1894,Z1894⟩,⟨Z2775,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,⟨Z1383,(R (R Z4898 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 Z2095 45),Z7159,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4266 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1486 93),Z5604,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z7378 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3041⟩,⟨⟨Z1108,Z4651,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6772 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z7637,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,Z4683,Z1118,Z1118⟩,⟨Z1749,Z6795,Z1749,Z1749⟩,⟨(R u49 Z2589 49),(R (R Z7653 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1226 u8 8),(R (R Z4827 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1924,(R (R Z6975 u44 44) u108 108),Z1924,Z1924⟩,⟨Z2780,(R (R Z7798 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1389,(R (R Z4903 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z7176,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨Z1500,Z5615,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z7489,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3046⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z1142,(R (R Z4759 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1788,(R (R Z6822 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2646,(R (R Z7684 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z282,Z3716,Z282,Z282⟩,⟨(R u93 Z1281 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R (R Z7046 u44 44) u108 108),Z1954,Z1954⟩,⟨Z2817,(R (R Z7830 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z554,(R (R Z4002 u8 8) u72 72),Z554,Z554⟩,⟨Z1409,(R Z5352 u84 84),Z1409,Z1409⟩,⟨Z2182,(R (R Z7247 u64 64) u128 128),Z2182,Z2182⟩,Z2973⟩,⟨⟨Z962,Z4435,Z962,Z962⟩,⟨(R u93 Z1532 93),Z5715,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z7518,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1171,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1171,Z1171⟩,⟨Z1828,(R (R Z6849 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z7712 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1333,(R (R Z4862 u8 8) u72 72),Z1333,Z1333⟩,⟨Z1983,(R (R Z7100 u44 44) u108 108),Z1983,Z1983⟩,Z2846⟩,⟨⟨Z671,(R (R Z4025 u8 8) u72 72),Z671,Z671⟩,⟨(R u12 Z1425 12),(R Z5380 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,(R (R Z7291 u64 64) u128 128),Z2215,Z2215⟩,Z2993⟩,⟨⟨Z999,(R Z4523 u103 103),Z999,Z999⟩,⟨(R u93 Z1580 93),(R Z5832 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7569,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,(R (R Z4810 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1860,Z6890,Z1860,Z1860⟩,⟨Z2754,(R (R Z7749 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z455 u77 77),Z3858,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1358,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨Z2042,(R (R Z7138 u44 44) u108 108),Z2042,Z2042⟩,Z2872⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4151,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5539,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z7347,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3026⟩,⟨⟨(R u93 Z1070 93),Z4615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u80 Z1644 80),Z6742,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z4714,Z1122,Z1122⟩,⟨Z1755,Z6802,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7661,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R (R Z4831 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1936,(R (R Z6991 u64 64) u128 128),Z1936,Z1936⟩,⟨Z2784,Z7803,Z2784,Z2784⟩⟩,⟨⟨(R Z509 u76 76),Z3885,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1393,Z5150,Z1393,Z1393⟩,⟨Z2144,Z7182,Z2144,Z2144⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z930 u84 84),Z4362,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1504 29),Z5654,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u109 Z2359 109) 112),(R (R Z7500 u64 64) u128 128),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,Z3050⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R (R Z4764 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1811,(R (R Z6828 u64 64) u128 128),Z1811,Z1811⟩,⟨Z2660,(R (R Z7696 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z292,Z3722,Z292,Z292⟩,⟨(R u93 Z1293 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,Z7059,Z1962,Z1962⟩,⟨Z2828,(R (R Z7836 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4007 u8 8) u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1413,(R Z5359 u84 84),Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z7251,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2979⟩,⟨⟨(R Z984 u84 84),Z4462,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1536 93),Z5747,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z7535,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1177,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1177,Z1177⟩,⟨Z1837,Z6858,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z7719,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3823,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R Z4867 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1993,(R (R Z7111 u44 44) u108 108),Z1993,Z1993⟩,Z2853⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4035 u8 8) u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1429 12),(R Z5407 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2232,Z7320,Z2232,Z2232⟩,Z2997⟩,⟨⟨Z1003,Z4551,Z1003,Z1003⟩,⟨(R u93 Z1592 93),Z5870,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z7574,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1202,(R (R Z4814 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1867,Z6908,Z1867,Z1867⟩,⟨Z2768,(R (R Z7762 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z470 12),Z3862,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1369,(R (R Z4886 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u112 Z2067 112),Z7146,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2879⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4163,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5563 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z7352 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3031⟩,⟨⟨(R u93 Z1083 93),(R Z4626 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6754,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z4731,Z1131,Z1131⟩,⟨Z1762,Z6810,Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z7667 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨(R Z1251 u72 72),(R (R Z4836 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1945,(R (R Z7009 u44 44) u108 108),Z1945,Z1945⟩,⟨Z2789,(R (R Z7811 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1400,(R Z5318 u84 84),Z1400,Z1400⟩,⟨(R Z2159 u44 44),Z7227,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2953⟩,⟨⟨Z934,Z4379,Z934,Z934⟩,⟨(R u29 Z1508 29),Z5671,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z7507,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1815,Z6833,Z1815,Z1815⟩,⟨Z2668,Z7700,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u72 72),Z3737,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1317,(R (R Z4853 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1969,Z7082,Z1969,Z1969⟩,⟨(R Z2836 u103 103),(R (R Z7848 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4012 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1417,(R Z5364 u84 84),Z1417,Z1417⟩,⟨Z2203,Z7266,Z2203,Z2203⟩,Z2985⟩,⟨⟨Z991,Z4479,Z991,Z991⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5767 u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2493 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,(R (R Z4801 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1845,(R (R Z6864 u44 44) u108 108),Z1845,Z1845⟩,⟨(R Z2731 u125 125),Z7728,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z420 1),Z3828,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z4872 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2000,Z7119,Z2000,Z2000⟩,(R Z2862 u64 64)⟩,⟨⟨(R u80 Z711 80),(R (R Z4043 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1433 12),Z5464,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2238 u108 108),(R (R Z7331 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3005⟩,⟨⟨Z1007,Z4583,Z1007,Z1007⟩,⟨(R Z1627 u16 16),Z6732,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z7582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3635,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1208,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1208,Z1208⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,⟨Z2772,(R (R Z7778 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨Z476,Z3873,Z476,Z476⟩,⟨Z1380,(R (R Z4891 u8 8) u72 72),Z1380,Z1380⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7153 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4183,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5588,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩,⟨⟨Z1099,(R Z4642 u103 103),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7634,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z4755 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1773,(R (R Z6817 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u113 Z2617 113),Z7673,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z265,Z3708,Z265,Z265⟩,⟨(R u29 Z1255 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z1949,Z1949⟩,⟨Z2797,(R (R Z7823 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z3995 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1405,(R Z5342 u84 84),Z1405,Z1405⟩,⟨Z2171,Z7239,Z2171,Z2171⟩,Z2964⟩,⟨⟨Z943,Z4414,Z943,Z943⟩,⟨(R u93 Z1528 93),(R Z5709 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z7513,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1821,(R (R Z6838 u64 64) u128 128),Z1821,Z1821⟩,⟨(R Z2677 u84 84),Z7706,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1328,(R (R Z4858 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1975,Z7091,Z1975,Z1975⟩,Z2840⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1421 12),(R Z5373 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2211 u44 44),(R (R Z7274 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2989⟩,⟨⟨Z995,Z4506,Z995,Z995⟩,⟨(R u29 Z1566 29),Z5777,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1851,(R (R Z6873 u64 64) u128 128),Z1851,Z1851⟩,⟨Z2748,(R (R Z7740 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2030,Z7124,Z2030,Z2030⟩,(R Z2866 u64 64)⟩,⟨⟨(R u15 Z742 15),Z4130,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨Z1452,Z5471,Z1452,Z1452⟩,⟨(R u45 Z2297 45),(R (R Z7342 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3016⟩,⟨⟨(R u29 Z1044 29),Z4595,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6737,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7598 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3651,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1216,(R (R Z4823 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u109 Z1905 109),(R (R Z6952 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R (R Z7786 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z495,Z3877,Z495,Z495⟩,⟨Z1384,(R (R Z4899 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u45 Z2096 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z2892 u128 128)⟩,⟨⟨Z883,(R Z4279 u84 84),Z883,Z883⟩,⟨(R u93 Z1489 93),Z5605,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R (R Z7380 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3042⟩,⟨⟨Z1111,Z4662,Z1111,Z1111⟩,⟨Z1712,Z6777,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7638,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3437,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,Z4686,Z1119,Z1119⟩,⟨Z1750,(R (R Z6799 u44 44) u108 108),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1229,(R (R Z4828 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1925,(R (R Z6981 u64 64) u128 128),Z1925,Z1925⟩,⟨Z2781,(R (R Z7799 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z506 u76 76),Z3882,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,(R Z5078 u84 84),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z7179,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z926,Z4319,Z926,Z926⟩,⟨(R u29 Z1501 29),Z5616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7490,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1143,Z1143⟩,⟨Z1799,Z6823,Z1799,Z1799⟩,⟨Z2648,(R (R Z7687 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z283,Z3718,Z283,Z283⟩,⟨(R u93 Z1286 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z7049,Z1956,Z1956⟩,⟨Z2818,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z558,(R (R Z4003 u8 8) u72 72),Z558,Z558⟩,⟨Z1410,(R Z5353 u84 84),Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z7248,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2975⟩,⟨⟨Z979,Z4442,Z979,Z979⟩,⟨(R u93 Z1533 93),Z5716,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z1172,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1172,Z1172⟩,⟨Z1830,(R (R Z6855 u64 64) u128 128),Z1830,Z1830⟩,⟨(R u49 Z2693 49),(R (R Z7716 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3774,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1335,(R (R Z4864 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1984,Z7101,Z1984,Z1984⟩,Z2847⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4026 u8 8) u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1426,(R Z5381 u84 84),Z1426,Z1426⟩,⟨Z2229,Z7309,Z2229,Z2229⟩,Z2994⟩,⟨⟨Z1000,Z4531,Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R Z5833 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7570,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,(R (R Z4811 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1863,(R (R Z6894 u44 44) u108 108),Z1863,Z1863⟩,⟨Z2762,(R (R Z7752 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨Z1359,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1359,Z1359⟩,⟨(R (R Z2052 u8 8) u48 48),Z7141,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,Z2873⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4155,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5541,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2306 45),Z7348,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3028⟩,⟨⟨(R u93 Z1076 93),Z4618,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u80 Z1646 80),Z6743,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2550 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z4722,Z1124,Z1124⟩,⟨Z1759,(R (R Z6805 u64 64) u128 128),Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z7662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4832 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1937,(R (R Z6994 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2785,Z7804,Z2785,Z2785⟩⟩,⟨⟨Z510,Z3886,Z510,Z510⟩,⟨Z1394,(R Z5171 u103 103),Z1394,Z1394⟩,⟨Z2156,(R (R Z7208 u44 44) u108 108),Z2156,Z2156⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z931 u84 84),Z4363,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1505 29),Z5660,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z7501,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,(R (R Z4765 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1812 u103 103),Z6829,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,Z7697,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3724,Z293,Z293⟩,⟨Z1304,(R (R Z4850 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1963,(R (R Z7061 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2831,(R (R Z7839 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4009 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R Z5360 u84 84),Z1414,Z1414⟩,⟨Z2187,(R (R Z7256 u64 64) u128 128),Z2187,Z2187⟩,Z2982⟩,⟨⟨(R Z985 u84 84),Z4466,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1553,Z5751,Z1553,Z1553⟩,⟨(R u112 (R u80 Z2470 80) 112),(R (R Z7545 u64 64) u128 128),(R u112 (R u80 Z2470 80) 112),(R u112 (R u80 Z2470 80) 112)⟩,(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1178,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1178,Z1178⟩,⟨(R Z1839 u44 44),Z6859,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3824,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1344,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1344,Z1344⟩,⟨Z1996,Z7112,Z1996,Z1996⟩,Z2856⟩,⟨⟨(R Z696 u13 13),(R (R Z4038 u8 8) u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u12 Z1430 12),(R Z5416 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2235,Z7321,Z2235,Z2235⟩,Z2998⟩,⟨⟨Z1004,Z4555,Z1004,Z1004⟩,⟨(R u93 Z1594 93),Z6714,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3620,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1203,(R (R Z4815 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1868 u108 108),(R (R Z6910 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R (R Z7769 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z3864,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,(R (R Z4887 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2068,Z7147,Z2068,Z2068⟩,Z2882⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4167,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),Z5581,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3032⟩,⟨⟨Z1091,(R Z4627 u103 103),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6755,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1132,Z1132⟩,⟨Z1763,(R (R Z6811 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3689,Z255,Z255⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4837 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1946,Z7010,Z1946,Z1946⟩,⟨Z2792,(R (R Z7818 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z3990 u8 8) u72 72),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1401,(R Z5325 u84 84),Z1401,Z1401⟩,⟨(R Z2160 u44 44),(R (R Z7231 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2958⟩,⟨⟨Z936,Z4383,Z936,Z936⟩,⟨(R u29 Z1509 29),Z5674,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z7508,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨(R Z1817 u103 103),Z6834,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,Z7701,Z2671,Z2671⟩⟩,⟨⟨(R Z297 u72 72),Z3738,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1321,(R (R Z4855 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1971,Z7084,Z1971,Z1971⟩,⟨(R Z2837 u103 103),(R (R Z7850 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4013 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1418,(R Z5369 u84 84),Z1418,Z1418⟩,⟨Z2205,(R (R Z7271 u64 64) u128 128),Z2205,Z2205⟩,Z2986⟩,⟨⟨Z992,(R Z4483 u103 103),Z992,Z992⟩,⟨(R u29 Z1557 29),Z5772,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1182,(R (R Z4802 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1847,(R (R Z6865 u44 44) u108 108),Z1847,Z1847⟩,⟨Z2734,(R (R Z7729 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z421 1),Z3829,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1349,(R (R Z4873 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2001,Z7120,Z2001,Z2001⟩,Z2863⟩,⟨⟨Z714,(R (R Z4046 u8 8) u72 72),Z714,Z714⟩,⟨Z1440,(R Z5465 u103 103),Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z7332,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3006⟩,⟨⟨Z1008,Z4585,Z1008,Z1008⟩,⟨(R Z1628 u64 64),Z6734,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z7584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1210,(R (R Z4819 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u45 Z1873 45),Z6926,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,(R (R Z7779 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1381,(R (R Z4892 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2083,(R (R Z7154 u44 44) u108 108),Z2083,Z2083⟩,Z2889⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4187,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1484 93),Z5595,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7376 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3037⟩,⟨⟨Z1105,(R Z4643 u103 103),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6766,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7635,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,(R (R Z4756 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1782,Z6818,Z1782,Z1782⟩,⟨Z2626,Z7674,Z2626,Z2626⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨(R u29 Z1260 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1950,Z7022,Z1950,Z1950⟩,⟨Z2807,(R (R Z7824 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3998 u8 8) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1406,(R Z5348 u84 84),Z1406,Z1406⟩,⟨Z2172,Z7240,Z2172,Z2172⟩,Z2965⟩,⟨⟨Z945,Z4422,Z945,Z945⟩,⟨(R u93 Z1529 93),Z5710,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),(R (R Z7515 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1167,Z1167⟩,⟨Z1822,(R (R Z6841 u44 44) u108 108),Z1822,Z1822⟩,⟨(R Z2678 u84 84),Z7707,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3763,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1329,(R (R Z4859 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1976,Z7095,Z1976,Z1976⟩,Z2841⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1422,(R (R Z5374 u84 84) u103 103),Z1422,Z1422⟩,⟨(R Z2212 u44 44),(R (R Z7275 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2990⟩,⟨⟨Z996,Z4513,Z996,Z996⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5778,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2508 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,(R (R Z4806 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1854,(R (R Z6877 u64 64) u128 128),Z1854,Z1854⟩,⟨Z2749,(R (R Z7741 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨Z2031,(R (R Z7127 u64 64) u128 128),Z2031,Z2031⟩,Z2867⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4138,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5472,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),Z7343,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3017⟩,⟨⟨(R u29 Z1056 29),Z4599,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6739,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3652,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1219,(R (R Z4824 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u109 Z1906 109),Z6954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R (R Z7790 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,⟨Z1385,(R (R Z4900 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u109 Z2110 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z894,(R Z4302 u84 84),Z894,Z894⟩,⟨(R u93 Z1490 93),Z5608,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z7381 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3043⟩,⟨⟨Z1114,Z4666,Z1114,Z1114⟩,⟨Z1723,(R (R Z6778 u64 64) u128 128),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z7639,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,Z4691,Z1120,Z1120⟩,⟨Z1751,Z6800,Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R (R Z7659 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1231,(R (R Z4829 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1928,(R (R Z6985 u44 44) u108 108),Z1928,Z1928⟩,⟨Z2782,(R (R Z7801 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R Z507 u76 76),Z3883,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1391,Z5117,Z1391,Z1391⟩,⟨Z2133,Z7180,Z2133,Z2133⟩,(R u113 Z2928 113)⟩,⟨⟨Z927,Z4331,Z927,Z927⟩,⟨(R u29 Z1502 29),(R Z5631 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7494 u44 44) u108 108),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3048⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R (R Z4761 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1800,Z6824,Z1800,Z1800⟩,⟨Z2651,Z7689,Z2651,Z2651⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨(R u93 Z1287 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,Z7050,Z1957,Z1957⟩,⟨Z2820,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4005 u8 8) u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1411,(R Z5354 u84 84),Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z7249,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2976⟩,⟨⟨Z980,Z4454,Z980,Z980⟩,⟨(R u93 Z1534 93),(R Z5729 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),(R (R Z7530 u64 64) u128 128),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1173,Z1173⟩,⟨Z1831,(R (R Z6856 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3794,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1336,(R (R Z4865 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1987,Z7103,Z1987,Z1987⟩,Z2850⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4027 u8 8) u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u12 Z1427 12),(R Z5388 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2230,(R (R Z7313 u44 44) u108 108),Z2230,Z2230⟩,Z2995⟩,⟨⟨Z1001,Z4539,Z1001,Z1001⟩,⟨(R u93 Z1583 93),(R Z5836 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),(R (R Z7571 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R (R Z4812 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1865 u108 108),Z6901,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2763,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z460 12),Z3860,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,(R (R Z4883 u8 8) u72 72),Z1360,Z1360⟩,⟨(R (R Z2055 u8 8) u48 48),(R (R Z7144 u64 64) u128 128),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,Z2876⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4159 u103 103),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u29 Z1468 29),Z5545,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7349,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3029⟩,⟨⟨(R u93 Z1077 93),Z4619,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u80 Z1649 80),Z6744,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2551 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,Z4726,Z1125,Z1125⟩,⟨Z1760,Z6806,Z1760,Z1760⟩,⟨(R u113 Z2605 113),Z7663,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1249 u84 84),(R (R Z4834 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1940,Z7001,Z1940,Z1940⟩,⟨Z2786,(R (R Z7807 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z3978 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1395,(R Z5316 u84 84),Z1395,Z1395⟩,⟨(R Z2157 u44 44),Z7210,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z932 u84 84),Z4370,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1506 29),Z5666,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z4766 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1813 u103 103),Z6830,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,(R (R Z7698 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z294 u72 72),Z3733,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨Z1966,Z7064,Z1966,Z1966⟩,⟨(R Z2834 u103 103),(R (R Z7842 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4010 u8 8) u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1415,(R Z5362 u84 84),Z1415,Z1415⟩,⟨(R Z2188 u108 108),Z7257,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2983⟩,⟨⟨(R Z986 u84 84),Z4467,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1554 29),Z5754,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R (R Z7546 u44 44) u108 108),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1179,(R (R Z4799 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1842 u44 44),(R (R Z6862 u64 64) u128 128),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2720 113),Z7723,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3826,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1345,(R (R Z4869 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1998,(R (R Z7117 u64 64) u128 128),Z1998,Z1998⟩,Z2859⟩,⟨⟨(R u80 Z708 80),(R (R Z4039 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1431,Z5433,Z1431,Z1431⟩,⟨(R Z2236 u108 108),Z7326,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2999⟩,⟨⟨Z1005,(R Z4559 u103 103),Z1005,Z1005⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z7579,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3632,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1205,(R (R Z4816 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1869 u108 108),Z6911,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,(R (R Z7776 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z472 12),Z3866,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,(R (R Z4888 u8 8) u72 72),Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z7148,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4175,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1474 29),Z5585,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3033⟩,⟨⟨Z1095,(R Z4638 u103 103),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6756,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,(R (R Z4753 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3691,Z256,Z256⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4838 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1947,(R (R Z7017 u44 44) u108 108),Z1947,Z1947⟩,⟨Z2795,(R (R Z7819 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z3991 u8 8) u72 72),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1402,(R Z5330 u84 84),Z1402,Z1402⟩,⟨(R Z2162 u44 44),(R (R Z7237 u64 64) u128 128),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2959⟩,⟨⟨Z941,Z4410,Z941,Z941⟩,⟨(R u29 Z1510 29),(R Z5686 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3076 u44 44)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1155,Z1155⟩,⟨Z1818,Z6835,Z1818,Z1818⟩,⟨Z2675,(R (R Z7704 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z298,Z3739,Z298,Z298⟩,⟨Z1322,(R (R Z4856 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1972,Z7086,Z1972,Z1972⟩,(R Z2838 u103 103)⟩,⟨⟨(R u12 Z579 12),(R (R Z4014 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),(R Z5370 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,(R (R Z7272 u44 44) u108 108),Z2209,Z2209⟩,Z2987⟩,⟨⟨Z993,Z4487,Z993,Z993⟩,⟨(R u29 Z1564 29),Z5773,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7553,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R (R Z4803 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1848,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1848,Z1848⟩,⟨Z2736,(R (R Z7731 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z4874 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2002,(R (R Z7121 u44 44) u108 108),Z2002,Z2002⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z722 u77 77),(R (R Z4047 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1443,Z5466,Z1443,Z1443⟩,⟨(R Z2240 u108 108),(R (R Z7336 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3009⟩,⟨⟨Z1009,Z4587,Z1009,Z1009⟩,⟨(R (R Z1629 u16 16) u64 64),Z6735,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7586,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3642,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1212,(R (R Z4820 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u45 Z1885 45),Z6947,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2774,(R (R Z7780 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1382,(R (R Z4893 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4258 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1485 93),Z5598,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R Z7377 u44 44) u108 108),Z2329,Z2329⟩,Z3038⟩,⟨⟨Z1107,(R Z4647 u103 103),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6768,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R (R Z7636 u44 44) u108 108),Z2575,Z2575⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z4757 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1783,Z6820,Z1783,Z1783⟩,⟨Z2628,(R (R Z7677 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3713,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1261 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1951,Z7037,Z1951,Z1951⟩,⟨Z2810,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z3999 u8 8) u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1407,(R Z5349 u84 84),Z1407,Z1407⟩,⟨Z2179,(R (R Z7241 u44 44) u108 108),Z2179,Z2179⟩,Z2968⟩,⟨⟨Z959,Z4426,Z959,Z959⟩,⟨(R u93 Z1530 93),Z5711,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7516,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3082⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1169,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1169,Z1169⟩,⟨Z1824,(R (R Z6847 u64 64) u128 128),Z1824,Z1824⟩,⟨(R Z2679 u84 84),Z7708,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1330,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1330,Z1330⟩,⟨Z1978,Z7096,Z1978,Z1978⟩,Z2843⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4022 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1423 12),(R Z5376 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2213 u44 44),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2991⟩,⟨⟨Z997,Z4515,Z997,Z997⟩,⟨(R u29 Z1568 29),Z5788,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,(R (R Z4807 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1856,(R (R Z6883 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2750,(R (R Z7747 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2033,Z7129,Z2033,Z2033⟩,Z2869⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4139,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1462 u76 76),Z5497,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2299 45),Z7344,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3018⟩,⟨⟨(R u29 Z1057 29),Z4610,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u80 Z1638 80),Z6740,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z7606,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3656,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1222 u8 8),(R (R Z4825 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z1917 109),Z6959,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z7792,Z2778,Z2778⟩⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,⟨Z1386,(R (R Z4901 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u109 Z2115 109),Z7174,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u49 Z2901 49)⟩,⟨⟨Z897,(R Z4310 u84 84),Z897,Z897⟩,⟨(R u93 Z1493 93),Z5610,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3044⟩,⟨⟨Z1116,Z4671,Z1116,Z1116⟩,⟨Z1735,Z6793,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32781 ok32781)
