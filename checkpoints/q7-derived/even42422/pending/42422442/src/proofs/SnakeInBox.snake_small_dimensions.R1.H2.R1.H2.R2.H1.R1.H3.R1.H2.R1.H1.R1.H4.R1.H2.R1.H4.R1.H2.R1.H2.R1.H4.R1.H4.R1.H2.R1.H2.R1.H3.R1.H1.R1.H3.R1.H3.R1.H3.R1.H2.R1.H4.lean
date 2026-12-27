import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112160789856286) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 1044920335634071572) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 1062950678941237296) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826975260727)) (node (node (lf 109960357789828) (lf 1736782) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953460909) (lf 936845489918836784) (lf 12953460909) (lf 12953460909)) (lf 9076798001593970114710) (lf 3391773)) (node (node (lf 954862087049461892) (lf 9298023799943902789678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526455) (lf 1108013062084804712) (lf 12953526455) (lf 12953526455)) (lf 7047258149) (lf 3342691)) (node (node (lf 1466531) (lf 698136016963354636) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 7305703364793423233038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906676909) (lf 864780749122306076))) (node (node (node (lf 1597579) (lf 138550008840236) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 1071941933532561430) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1062963873617641552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1040507)) (node (node (lf 112710479093899) (lf 711654508266242076) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950764785684) (lf 114361558589520) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 2056395) (lf 3227943)) (node (node (lf 963870386419851398) (lf 1144014369366589494) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 5534653800828964536328) (lf 2056383) (lf 2056383)) (lf 15369543845) (lf 3219847)) (node (node (lf 30239724199943) (lf 936833944040112140) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 8781695092272004923406) (lf 565315) (lf 565315)) (lf 1144045712696983726) (lf 918841537910636588))) (node (node (node (lf 13221568645) (lf 14362771508) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 1130533259848810532) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 9076861048134287851600) (lf 14027432137) (lf 14027432137)) (lf 14093884496544365527102)) (node (node (lf 96217938911371) (lf 963864888860835870) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1130531062973005892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523603999) (lf 3506487)) (node (node (lf 10478164998020038606860) (lf 129752774959212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 6493929530858903093260) (lf 4094009373) (lf 4094009373)) (lf 16577847527) (lf 10940039198)) (node (node (lf 12416508069) (lf 747682759824424974) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 828759098526138390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1071986469257216176) (lf 1135007172595253302))) (node (node (node (lf 4764917767) (lf 15033958464) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 1044926383417786406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098999269653364884) (lf 3293443)) (node (node (lf 1220629) (lf 7527055302971760164908) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1130537660177088582) (lf 101717107859607) (lf 101717107859607)) (lf 106994141370981130044981282) (lf 3211591)) (node (node (lf 8191210140077751713934) (lf 882790748243132424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9076897039547911536652) (lf 8523358271) (lf 8523358271)) (lf 15906726091) (lf 1335374)) (node (node (lf 15637880969) (lf 1130534357884059662) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614601) (lf 9076680879959936892964) (lf 114912455614601) (lf 114912455614601)) (lf 139104664576181) (lf 94568469331996)))) (node (node (node (node (lf 548871) (lf 15033679902) (lf 548871) (lf 548871)) (node (lf 59926672416811) (lf 1130534358286712852) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162573) (lf 8560226095687728234544) (lf 59928820162573) (lf 59928820162573)) (lf 140204310192311)) (node (node (lf 11476770955) (lf 17046683726) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1062946279485440048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1827037) (lf 3522845)) (node (node (lf 30238650327059) (lf 117661167370286) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 1099008061853302892) (lf 499763) (lf 499763)) (lf 7852564549) (lf 3309929)) (node (node (lf 10773348927598900822020) (lf 738675560435449868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926223028284) (lf 9076590795872761413646) (lf 175926223028284) (lf 175926223028284)) (lf 139104127393965) (lf 878296495940796446))) (node (node (node (lf 872488965) (lf 13423198254) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1130500274499485732) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1062977067757174888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056427)) (node (node (lf 112711552835717) (lf 9371756723147742019612) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 129754721378412) (lf 134702859493557) (lf 134702859493557)) (lf 6241755165) (lf 3391789)) (node (node (lf 172041) (lf 1135023667215827008) (lf 172041) (lf 172041)) (node (lf 1400987) (lf 6493929528659879837704) (lf 1400987) (lf 1400987)) (lf 7986815079) (lf 3441021)) (node (node (lf 10847144907794593103878) (lf 1062934733606715404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 6493929535256949604372) (lf 1663171) (lf 1663171)) (lf 1958121) (lf 109964250431534))) (node (node (node (lf 11074183301) (lf 13423263798) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 1130537657895387172) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 9076897092324469669996) (lf 16309199059) (lf 16309199059)) (lf 17114833121)) (node (node (lf 95667109314694) (lf 9371729702649489375262) (lf 95667109314694) (lf 95667109314694)) (node (lf 65425170161703) (lf 1130534361507938372) (lf 65425170161703) (lf 65425170161703)) (lf 17114587351) (lf 3350935)) (node (node (lf 14832345229) (lf 698136016694919176) (lf 14832345229) (lf 14832345229)) (node (lf 12953559213) (lf 9002749775282748817420) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 13087637548)) (node (node (lf 15637815463) (lf 138001058480142) (lf 15637815463) (lf 15637815463)) (node (lf 1468229558850871362) (lf 828759099465662500) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 16443662547) (lf 13423108174))) (node (node (node (lf 11208302727) (lf 1638478) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 1071947981182058534) (lf 35737416622125) (lf 35737416622125)) (lf 135804116164807) (lf 3547567)) (node (node (lf 3557007381) (lf 9298023798844391161900) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 1062963871671484496) (lf 135801968418967) (lf 135801968418967)) (lf 1876131) (lf 3408207)) (node (node (lf 15101075613) (lf 936833943771676680) (lf 15101075613) (lf 15101075613)) (node (lf 4228243487) (lf 9002677718788222386190) (lf 4228243487) (lf 4228243487)) (lf 15772246187) (lf 1753123)) (node (node (lf 1044936279761125512) (lf 698140415546802196) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 8707800041680603316260) (lf 128106595131529) (lf 128106595131529)) (lf 134705544077493) (lf 10469621788)))) (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 792718756635082774) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9076843016143592292400) (lf 130305886871693) (lf 130305886871693)) (lf 1112522164304265398)) (node (node (lf 13624500363) (lf 17047388286) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 1098975076504469552) (lf 12282388627) (lf 12282388627)) (lf 1810587) (lf 3490079)) (node (node (lf 100615985488007) (lf 9372080992216517935150) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 1108015258960576620) (lf 1564861) (lf 1564861)) (lf 16443580645) (lf 3309933)) (node (node (lf 12148056197) (lf 792718755963994124) (lf 12148056197) (lf 12148056197)) (node (lf 12953575601) (lf 1071957875914293262) (lf 12953575601) (lf 12953575601)) (lf 69826438291535) (lf 918823944785068062))) (node (node (node (lf 2483134469) (lf 15033810990) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1130511269615927332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806735) (lf 1099009163311087726) (lf 61028331806735) (lf 61028331806735)) (lf 14020088513050138345532)) (node (node (lf 918828891447050372) (lf 9298023790048298139676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 134152767889524) (lf 103915996881045) (lf 103915996881045)) (lf 15101304989) (lf 3178801)) (node (node (lf 253979) (lf 139651399532622) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 828759097586614280) (lf 1548349) (lf 1548349)) (lf 7449927751) (lf 3383707)) (node (node (lf 15503581351) (lf 1098963530625744908) (lf 15503581351) (lf 15503581351)) (node (lf 1459221259480481796) (lf 828759098391920660) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1941737) (lf 1135002774548742190))) (node (node (node (lf 1006706695) (lf 15033876534) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 1130500274633703462) (lf 131403384971407) (lf 131403384971407)) (lf 16309182611) (lf 2072801)) (node (node (lf 3422740499) (lf 900825489194090526) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 1130538759554515012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843421) (lf 3522881)) (node (node (lf 10551960982613777399830) (lf 738675560167014408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 882806691430170636) (lf 12684992669) (lf 12684992669)) (lf 197919140266084) (lf 12215148598)) (node (node (lf 12416589989) (lf 1130512367651176462) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497927) (lf 8560081973902582349860) (lf 118210990497927) (lf 118210990497927)) (lf 16309182643) (lf 139651399532611))) (node (node (node (lf 13355835527) (lf 16913072252) (lf 13355835527) (lf 13355835527)) (node (lf 167130062790700) (lf 1107976778201088038) (lf 167130062790700) (lf 167130062790700)) (lf 122609976533143) (lf 3293449)) (node (node (lf 117110136283283) (lf 1144024268058640428) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1130537660848177232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892515) (lf 3211601)) (node (node (lf 15033958558) (lf 1062934733338279944) (lf 15033958558) (lf 15033958558)) (node (lf 12953575599) (lf 6125057700878335901710) (lf 12953575599) (lf 12953575599)) (lf 68726792478765) (lf 1835075)) (node (node (lf 3154485291) (lf 1130494775867523092) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 9003056033251550101540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1103514964915290292) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 11543363628) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 891797948437413910) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 1062957276547874884) (lf 130306960629957) (lf 130306960629957)) (lf 974953)) (node (node (lf 42334217805837) (lf 16913268860) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 107764488822852) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3309861)) (node (node (lf 819742003734659206) (lf 116561655808054) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 1108016360619688046) (lf 2056381) (lf 2056381)) (lf 15906676933) (lf 3482023)) (node (node (lf 125906229502117) (lf 882790748511567884) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 9002893891570336563214) (lf 12953526449) (lf 12953526449)) (lf 16040943791) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1130517866685792292) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 8781695123058330501190) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 1171471) (lf 9371864809538799108124) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1130512371275055172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353181) (lf 3326259)) (node (node (lf 1269899) (lf 139653010751614) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 9002650696090946486284) (lf 8389140541) (lf 8389140541)) (lf 6912794663) (lf 3506559)) (node (node (lf 100617059360903) (lf 698140415144149006) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 1098979474081218580) (lf 125908377215173) (lf 125908377215173)) (lf 1941681) (lf 116560313475124))) (node (node (node (lf 1543626759) (lf 112163071557696) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 891803996086911014) (lf 131404458745999) (lf 131404458745999)) (lf 121510330671253) (lf 139654889996480)) (node (node (lf 12013723795) (lf 918821190637289502) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1062958374113345606) (lf 101717107957911) (lf 101717107957911)) (lf 827459) (lf 3227973)) (node (node (lf 14966579351) (lf 792718755695558664) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 8781541968785162420236) (lf 1564735) (lf 1564735)) (lf 1908937) (lf 1638435)) (node (node (lf 15637880997) (lf 1130531059349127182) (lf 15637880997) (lf 15637880997)) (node (lf 114912455614661) (lf 9076590807967389319204) (lf 114912455614661) (lf 114912455614661)) (lf 68727329415221) (lf 14228414542))) (node (node (node (lf 1122313) (lf 14362968140) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 882802294390292528) (lf 12953460911) (lf 12953460911)) (lf 999917328870719638) (lf 3162383)) (node (node (lf 117110136283269) (lf 954863188238057518) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1071984265065775208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3318163)) (node (node (lf 417827) (lf 1098963530357309448) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 8781388847497343172622) (lf 17114325175) (lf 17114325175)) (lf 15906726093) (lf 17046986878)) (node (node (lf 11745468587) (lf 138001058529300) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7674638259462424887334) (lf 1663051) (lf 1663051)) (lf 8523800691) (lf 98966650126366))))) (node (node (node (node (node (lf 90117) (lf 10603839518) (lf 90117) (lf 90117)) (node (lf 15771984011) (lf 1130531059751780372) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 8781532981377116962864) (lf 1679437) (lf 1679437)) (lf 140204310421719)) (node (node (lf 1138699) (lf 1753166) (lf 1138699) (lf 1138699)) (node (lf 1581233) (lf 1130517867491098672) (lf 1581233) (lf 1581233)) (lf 778333) (lf 3440925)) (node (node (lf 954862087519248516) (lf 9371810776238875213870) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 1130538761970434152) (lf 12953526453) (lf 12953526453)) (lf 7852630117) (lf 3178857)) (node (node (lf 1351717) (lf 1130481581190922252) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 7674638246268285353998) (lf 1581121) (lf 1581121)) (lf 16980484269) (lf 89620667285532))) (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 747687708499165220) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1071971072872398928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072827)) (node (node (lf 112711552835723) (lf 900814493943431196) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 138002669437008) (lf 101716973740181) (lf 101716973740181)) (lf 1663131) (lf 3309863)) (node (node (lf 1543675913) (lf 117661167517760) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 828739306377019400) (lf 1466539) (lf 1466539)) (lf 9003074085041038983332) (lf 3375485)) (node (node (lf 56628540203047) (lf 1130517865075179532) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 9003056021156922195982) (lf 581699) (lf 581699)) (lf 16040960233) (lf 94568939372588))) (node (node (node (lf 10000375941) (lf 15033860148) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 1071946881670430756) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206729) (lf 9076861061328427384936) (lf 15101206729) (lf 15101206729)) (lf 17114783983)) (node (node (lf 96217938911367) (lf 9371720695450234617886) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 1062957274601717828) (lf 1499191) (lf 1499191)) (lf 15101321431) (lf 3359035)) (node (node (lf 10537312397) (lf 130852286586990) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 6493992581253686394892) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 10603749406)) (node (node (lf 11208532105) (lf 1130494775464869902) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 9076861016248450646038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852679219) (lf 1144014371850010678))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 1130531060959739942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098995421161226388) (lf 3326211)) (node (node (lf 1946329107) (lf 783720898397323308) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 1130538759688732742) (lf 135802102669479) (lf 135802102669479)) (lf 1892581) (lf 3227975)) (node (node (lf 12953313437) (lf 1130511267736879112) (lf 12953313437) (lf 12953313437)) (node (lf 4228309039) (lf 6493920524759159963662) (lf 4228309039) (lf 4228309039)) (lf 15906726059) (lf 639043)) (node (node (lf 828759099600830600) (lf 1098963530759962638) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147913) (lf 7674737337554715590692) (lf 128106595147913) (lf 128106595147913)) (lf 134706483601589) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549069316126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1130538756333289492) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8781587024572645507120) (lf 59928551661581) (lf 59928551661581)) (lf 135805189939383)) (node (node (lf 13624254603) (lf 1753300) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 1130533260654116912) (lf 12282405043) (lf 12282405043)) (lf 1810643) (lf 3359007)) (node (node (lf 100615985488019) (lf 1144024268192858158) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 1130537662727225452) (lf 516147) (lf 516147)) (lf 7852564517) (lf 3342697)) (node (node (lf 12148121765) (lf 1130493675819008012) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047702576) (lf 891813890819145742) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9298226494919463764140) (lf 819744752982736926))) (node (node (node (lf 1409359877) (lf 11677581358) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 101166076878884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 1099005864776204392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072701)) (node (node (lf 112711552966797) (lf 900819991501651996) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 138004548485228) (lf 101716973625493) (lf 101716973625493)) (lf 8389369885) (lf 3457325)) (node (node (lf 153933104447496) (lf 1144030866470584384) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056363) (lf 828744803935240200) (lf 2056363) (lf 2056363)) (lf 7047274567) (lf 3506557)) (node (node (lf 10847144912192639614982) (lf 1130533258238197772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 828744804740546580) (lf 1613893) (lf 1613893)) (lf 16040927441) (lf 918829992434565166))) (node (node (node (lf 13221666949) (lf 112162400469046) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 1107975678689460260) (lf 131403519221903) (lf 131403519221903)) (lf 14295916691) (lf 2089185)) (node (node (lf 95668115988618) (lf 7527082316872943042590) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633159703) (lf 1098986071620747332) (lf 65424633159703) (lf 65424633159703)) (lf 14967038111) (lf 3375425)) (node (node (lf 8117414155484147122316) (lf 1130481580922486792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 828759097855049740) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 11678277678)) (node (node (lf 12416508041) (lf 882790748645785614) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 7231916400593078714404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443662515) (lf 14362935459))) (node (node (node (lf 13355786375) (lf 1736904) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381430828) (lf 1130534359494672422) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 118211661586583) (lf 3178761)) (node (node (lf 29139004465157) (lf 918844286689706028) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 1130533262801600592) (lf 105015642742935) (lf 105015642742935)) (lf 1925351) (lf 3457359)) (node (node (lf 12886196380) (lf 1130517864806744072) (lf 12886196380) (lf 12886196380)) (node (lf 8523341871) (lf 6493929531958414721038) (lf 8523341871) (lf 8523341871)) (lf 9224444023324234301610) (lf 1753251)) (node (node (lf 1044936280432230536) (lf 738675560972320788) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035209) (lf 8781587017975575740452) (lf 128107132035209) (lf 128107132035209)) (lf 1135041812513980628) (lf 14228357148)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1130500273559961622) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 9076861030542101807152) (lf 130306155323589) (lf 130306155323589)) (lf 9372058511608756486326)) (node (node (lf 7453250302387237781643) (lf 1835222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1130537658700693552) (lf 16308953267) (lf 16308953267)) (lf 1827027) (lf 3178789)) (node (node (lf 118208171532423) (lf 9372080995515052818484) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1130538762238869612) (lf 1548467) (lf 1548467)) (lf 15638241477) (lf 3162479)) (node (node (lf 15369412773) (lf 1130500272888872972) (lf 15369412773) (lf 15369412773)) (node (lf 1581247) (lf 1098979473678565390) (lf 1581247) (lf 1581247)) (lf 69826438094895) (lf 1134996726899245086))) (node (node (node (lf 4630618117) (lf 138550143057966) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 891802896575283236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 1108019661100728436) (lf 61028197556239) (lf 61028197556239)) (lf 16980549869)) (node (node (lf 918828892453707914) (lf 9371810766343270563868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460773) (lf 138005085356148) (lf 134702859460773) (lf 134702859460773)) (lf 14832804045) (lf 3211569)) (node (node (lf 1286299) (lf 138552693817468) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1062950676256882696) (lf 4362575925) (lf 4362575925)) (lf 7449927719) (lf 3408255)) (node (node (lf 12282290311) (lf 1130537656284774412) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 8560081965106489327636) (lf 117111747322053) (lf 117111747322053)) (lf 15906709713) (lf 1144009973803499566))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (node (lf 105015105872015) (lf 138001058676774) (lf 105015105872015) (lf 105015105872015)) (lf 134704470319301) (lf 2072769)) (node (node (lf 10134659219) (lf 864777995108745246) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1130517868967493702) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1843409) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 1130493675550572552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 936849886958714892) (lf 16980091053) (lf 16980091053)) (lf 15638257865) (lf 12214362166)) (node (node (lf 11879620745) (lf 936833944174329870) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 8707655926492527198244) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9224480056519836713138) (lf 112161125417036))) (node (node (node (lf 11208417415) (lf 17047289982) (lf 11208417415) (lf 11208417415)) (node (lf 11879702701) (lf 1130538757541249062) (lf 11879702701) (lf 11879702701)) (lf 135804653068439) (lf 3326217)) (node (node (lf 99516339626117) (lf 954875282731925548) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1130538760359821392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990891) (lf 3244369)) (node (node (lf 15033958556) (lf 1130533257969762312) (lf 15033958556) (lf 15033958556)) (node (lf 12953575583) (lf 6493992582353198022670) (lf 12953575583) (lf 12953575583)) (lf 68726792429613) (lf 1835203)) (node (node (lf 7181017131) (lf 792718756500865044) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 9076861023945032040484) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298262528114529304756) (lf 139648446742556)))) (node (node (node (node (lf 1597575) (lf 14228488236) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1044920335768289302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 936857586492899398) (lf 121509793800333) (lf 121509793800333)) (lf 958569)) (node (node (lf 9887652997285959254020) (lf 17047486590) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 138001864130628) (lf 64324987412517) (lf 64324987412517)) (lf 1728715) (lf 3326245)) (node (node (lf 963857191810515078) (lf 117661167435830) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 1130538762373087342) (lf 1564851) (lf 1564851)) (lf 15906676901) (lf 3252619)) (node (node (lf 125906229436549) (lf 1130511268005314572) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 8781541969884674048014) (lf 12953526449) (lf 12953526449)) (lf 16040911023) (lf 109962706837548))) (node (node (node (lf 9463472261) (lf 13423247412) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1044925283906158628) (lf 61026184060967) (lf 61026184060967)) (node (lf 184723389923404) (lf 9076861042636729712710) (lf 184723389923404) (lf 184723389923404)) (lf 69826975227967)) (node (node (lf 43433863667727) (lf 1144000075715428380) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 936856485035114564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826911) (lf 3391797)) (node (node (lf 1286173) (lf 1144052857240010876) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 5534689831825006821388) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 3539327)) (node (node (lf 127005875364007) (lf 1130485979371716622) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 9076861015148939018260) (lf 117111478853765) (lf 117111478853765)) (lf 15906513073) (lf 123157383241780))) (node (node (node (lf 2617368583) (lf 12885540928) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 1130512369261789222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 134704470204565) (lf 3162371)) (node (node (lf 14161207443) (lf 9371864810638310735902) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 1130533262130511942) (lf 135802102669491) (lf 135802102669491)) (lf 827427) (lf 3293509)) (node (node (lf 12819095695) (lf 1130500272620437512) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 9003056020057410568204) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 1638595)) (node (node (lf 15637717129) (lf 1062934733740933134) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147973) (lf 936849888569327652) (lf 128106595147973) (lf 128106595147973)) (lf 8389566565) (lf 138552693514364))) (node (node (node (lf 145136138895364) (lf 15034056780) (lf 145136138895364) (lf 145136138895364)) (node (lf 1450159) (lf 1130511270421233712) (lf 1450159) (lf 1450159)) (lf 1108007568553951382) (lf 3244303)) (node (node (lf 810733704834072708) (lf 963870387492798510) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 1130534363923857512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315726437) (lf 3514795)) (node (node (lf 1351843) (lf 1130537656016338952) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9002749776382260445198) (lf 12819226783) (lf 12819226783)) (lf 15906726061) (lf 17046683715)) (node (node (lf 11611234443) (lf 882790749048438804) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8781541983078813581350) (lf 15772262603) (lf 15772262603)) (lf 7986896951) (lf 100066161770526))))) (node (node (node (node (node (lf 286725) (lf 14228373534) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 1062934734143586324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 8560181059691454447664) (lf 59928820162629) (lf 59928820162629)) (lf 135805995245751)) (node (node (lf 1006739467) (lf 1835086) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1044931880975925296) (lf 1466419) (lf 1466419)) (lf 761883) (lf 3473693)) (node (node (lf 1237015) (lf 918844286823923758) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1071986464089030764) (lf 105565532897460) (lf 105565532897460)) (lf 7315693637) (lf 3211625)) (node (node (lf 10773132750418740527108) (lf 698139315498287116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047702576) (lf 8560081961807954444302) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906480301) (lf 116559172567068))) (node (node (node (lf 7158066364012550996100) (lf 100067235512366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 1130494776941264932) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1098992670636671056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089211)) (node (node (lf 95118293049477) (lf 7527046286976412385308) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 127555698122856) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 188437) (lf 1144024269400817728) (lf 188437) (lf 188437)) (node (lf 1466523) (lf 6493920521460625080328) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 3391869)) (node (node (lf 10846928735012479320070) (lf 1044920335097200652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 9076861011850404134926) (lf 1614019) (lf 1614019)) (lf 1958125) (lf 107213927071788))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1130534359360454692) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9076897090125446414440) (lf 1728595) (lf 1728595)) (lf 9408965512754617893054)) (node (node (lf 783713206178758790) (lf 900815593589293086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258023) (lf 1130533261996294212) (lf 65424633258023) (lf 65424633258023)) (lf 17114603743) (lf 3473723)) (node (node (lf 12684861589) (lf 698134917183275016) (lf 12684861589) (lf 12684861589)) (node (lf 8389107741) (lf 828752500785184780) (lf 8389107741) (lf 8389107741)) (lf 16040911015) (lf 11544059948)) (node (node (lf 15637733541) (lf 792718756098211854) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172895966150788) (lf 6494001601647080685604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986896947) (lf 1135012670153392192))) (node (node (node (lf 9597689991) (lf 139650862661696) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 1062940781927301158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002017000365523092) (lf 3350935)) (node (node (lf 29139004465171) (lf 900818893063749676) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 1044949473161969744) (lf 135802102669463) (lf 135802102669463)) (lf 1925349) (lf 3293511)) (node (node (lf 15100797085) (lf 891797947497889800) (lf 15100797085) (lf 15100797085)) (node (lf 4228309023) (lf 828743704826249230) (lf 4228309023) (lf 4228309023)) (lf 16040943819) (lf 1736867)) (node (node (lf 1044936280432230564) (lf 1130537656418992142) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035269) (lf 8781541981979301953572) (lf 128107132035269) (lf 128107132035269)) (lf 139104664461493) (lf 13423050780)))) (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 738675561106538518) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 9002947953457562779696) (lf 130305886871749) (lf 130305886871749)) (lf 1144050111280365782)) (node (node (lf 11476787339) (lf 1835220) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1071953478740197424) (lf 12148170899) (lf 12148170899)) (lf 1810635) (lf 3408159)) (node (node (lf 118208171532435) (lf 116559910125614) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 1108015258624950299) (lf 516139) (lf 516139)) (lf 6778560549) (lf 3195245)) (node (node (lf 11611185285) (lf 747682759690207244) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 936849887092932622) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 864780749256523806))) (node (node (node (lf 2483101701) (lf 14228504622) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 138001058660388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028331806791) (lf 1108013064030961768) (lf 61028331806791) (lf 61028331806791)) (lf 14020088513050675347516)) (node (node (lf 774704907278172292) (lf 7527091322972686172188) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 130854233006190) (lf 134702591025317) (lf 134702591025317)) (lf 15101305045) (lf 3457327)) (node (node (lf 1269787) (lf 9372081002112122585152) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (lf 7047274535) (lf 3539325)) (node (node (lf 12282355879) (lf 1071941932861472780) (lf 12282355879) (lf 12282355879)) (node (lf 1459208065340948484) (lf 6493992585651732906004) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1958097) (lf 918841538044854318))) (node (node (node (lf 13221798021) (lf 14228570166) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 1130538757407031332) (lf 96218744414351) (lf 96218744414351)) (lf 16309215443) (lf 2089153)) (node (node (lf 95668115988614) (lf 810734799580200990) (lf 95668115988614) (lf 95668115988614)) (node (lf 11437260579116744491030) (lf 1130537660042870852) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 17114587295) (lf 3408193)) (node (node (lf 1302559) (lf 698139315229851656) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8781442889593360089100) (lf 12685058205) (lf 12685058205)) (lf 9076870068535266164902) (lf 13087653934)) (node (node (lf 15637880999) (lf 1130511268139532302) (lf 15637880999) (lf 15637880999)) (node (lf 1468229558381068294) (lf 7305703376888051138596) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 16577880275) (lf 15034024099))) (node (node (node (lf 10134610055) (lf 1753288) (lf 10134610055) (lf 10134610055)) (node (lf 167129056133164) (lf 1098969578946330662) (lf 167129056133164) (lf 167129056133164)) (lf 135804116164759) (lf 3211529)) (node (node (lf 99516339626131) (lf 109962706141228) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 1071971070926241872) (lf 135802505322647) (lf 135802505322647)) (lf 1990887) (lf 3539279)) (node (node (lf 15033680028) (lf 1044920334828765192) (lf 15033680028) (lf 15033680028)) (node (lf 8523341855) (lf 828744804337893390) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 1753155)) (node (node (lf 1044936280432214152) (lf 1130493676355878932) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249747652) (lf 9002947946860493013028) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135041812513980596) (lf 14362574876)))) (node (node (node (node (lf 1138823) (lf 13423181868) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 138001058545686) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 9076897059339120836656) (lf 114912724033677) (lf 114912724033677)) (lf 7986913385)) (node (node (lf 1155085) (lf 16913186940) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1107982275759226928) (lf 16308920467) (lf 16308920467)) (lf 1827019) (lf 3195173)) (node (node (lf 118209782210711) (lf 900825490804703286) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 1099009161364930670) (lf 1548459) (lf 1548459)) (lf 15638241445) (lf 3244399)) (node (node (lf 15369281669) (lf 101165472776204) (lf 15369281669) (lf 15369281669)) (node (lf 12953559225) (lf 1107986672933322766) (lf 12953559225) (lf 12953559225)) (lf 13503584176538450182190) (lf 783720904101576748))) (node (node (node (lf 2483200005) (lf 139649654702126) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 1130512369127571492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 9003056050843736145988) (lf 61028197523471) (lf 61028197523471)) (lf 16980549821)) (node (node (lf 7527046286980775231620) (lf 117661167222812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 138005219573878) (lf 134702322458773) (lf 134702322458773)) (lf 14832803997) (lf 3244337)) (node (node (lf 1302683) (lf 15034138824) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 9076861008551869251592) (lf 4362575917) (lf 4362575917)) (lf 7986798663) (lf 3441023)) (node (node (lf 15503646887) (lf 1107970729880502284) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 9002803822876323872788) (lf 125907840344261) (lf 125907840344261)) (lf 15906709681) (lf 864790095440904244))) (node (node (node (lf 2617319431) (lf 139650191573046) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746023) (lf 882796796832153638) (lf 131404458746023) (lf 131404458746023)) (lf 117112149942421) (lf 16980385985)) (node (node (lf 12013707411) (lf 116561655611422) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 1044943975603830854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 843877) (lf 3178821)) (node (node (lf 10671546511) (lf 747682759421771784) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 1044936278015803404) (lf 16980091037) (lf 16980091037)) (lf 1908967) (lf 12886237248)) (node (node (lf 15637815461) (lf 1130517865209397262) (lf 15637815461) (lf 15637815461)) (node (lf 8486466154191170060422) (lf 8781442902787499622436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007157) (lf 112163272900684))) (node (node (node (lf 13355901063) (lf 13690847308) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 101166882185264) (lf 106114751783085) (lf 106114751783085)) (lf 135804116066455) (lf 3195149)) (node (node (lf 117108525670533) (lf 117659287535660) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1062977065811017832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990819) (lf 3293521)) (node (node (lf 303139) (lf 1071941932593037320) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7305649321597894688782) (lf 12819292335) (lf 12819292335)) (lf 68726792233005) (lf 16912769148)) (node (node (lf 3154468875) (lf 792714906532446228) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747592) (lf 9076897052742051069988) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135041811574325428) (lf 94568603549726)))) (node (node (node (node (lf 1204363) (lf 14362705964) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1130531059885998102) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1071965575314260038) (lf 130305886822541) (lf 130305886822541)) (lf 2056315)) (node (node (lf 9887797121270128132100) (lf 139654889193596) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 108864000450630) (lf 64324987297813) (lf 64324987297813)) (lf 2056403) (lf 3162407)) (node (node (lf 963870386419851410) (lf 123158725574710) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 1130538762775740532) (lf 1564843) (lf 1564843)) (lf 16443547845) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 891797947766325260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581241) (lf 8781587005880947834894) (lf 1581241) (lf 1581241)) (lf 17114718383) (lf 109962706051116))) (node (node (node (lf 10000343173) (lf 112162266251316) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 1130531060825522212) (lf 61026184060943) (lf 61026184060943)) (node (lf 22549241932) (lf 9003056057440805912656) (lf 22549241932) (lf 22549241932)) (lf 14093884496544902529118)) (node (node (lf 9961448981879698046982) (lf 1144030864054665244) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 1130517868833275972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8523604047) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 1144052852273938510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 6493920523659648335884) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 10940022812)) (node (node (lf 8486322024707295297670) (lf 738675560569667598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 6493992586751244533782) (lf 125907571875973) (lf 125907571875973)) (lf 1908913) (lf 864791194952532022))) (node (node (node (lf 4764852231) (lf 14228652096) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 936839992360697894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098999269653364932) (lf 3195139)) (node (node (lf 14161436819) (lf 1134993975838097438) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091735) (lf 1071965573368102982) (lf 105015777091735) (lf 105015777091735)) (lf 876647) (lf 3342661)) (node (node (lf 14966579343) (lf 101165472743432) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 9076842996352382992396) (lf 4362592303) (lf 4362592303)) (lf 7449960491) (lf 13691543628)) (node (node (lf 12416589961) (lf 1130533258372415502) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 1062950678135930916) (lf 110514274869385) (lf 110514274869385)) (lf 8389566517) (lf 139652205142142))) (node (node (node (lf 13490004103) (lf 138552156323916) (lf 13490004103) (lf 13490004103)) (node (lf 12953460911) (lf 891809493645049904) (lf 12953460911) (lf 12953460911)) (lf 1108003719927611542) (lf 3424537)) (node (node (lf 954848892909928580) (lf 9297978763947629002798) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 1099005862830047336) (lf 106115288719541) (lf 106115288719541)) (lf 7852597349) (lf 3195235)) (node (node (lf 1368227) (lf 1107970729612066824) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 7674593210272011567118) (lf 17114325167) (lf 17114325167)) (lf 130307900154029) (lf 783715955829489692)) (node (node (lf 15772000427) (lf 891797948303196180) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 8781587019075087368230) (lf 13758980235) (lf 13758980235)) (lf 8523800679) (lf 105563719991326))))) (node (node (node (node (node (lf 548869) (lf 14362591262) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1071941933398343700) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8781541988576371720240) (lf 44535388872717) (lf 44535388872717)) (lf 140204310323415)) (node (node (lf 9597722763) (lf 16912449614) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 1130531061630828592) (lf 3691421747) (lf 3691421747)) (lf 104576584825608356753915930) (lf 3490077)) (node (node (lf 3691241495) (lf 109962840358958) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 1130534364192292972) (lf 516157) (lf 516157)) (lf 7315693605) (lf 3228009)) (node (node (lf 10773348923200854310916) (lf 698140415009931276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702576) (lf 9002803819577788989454) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 130307497500845) (lf 774708756708950046))) (node (node (node (lf 1089541) (lf 105564793733166) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 792723704772952100) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1107999869891428432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056435)) (node (node (lf 112710479093893) (lf 954858788983521308) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 138004280049768) (lf 103916265447573) (lf 103916265447573)) (lf 8389369933) (lf 3375405)) (node (node (lf 188425) (lf 9371864829330008408128) (lf 188425) (lf 188425)) (node (lf 2056371) (lf 828743704423596040) (lf 2056371) (lf 2056371)) (lf 7449944167) (lf 3416479)) (node (node (lf 10847144912193109418018) (lf 1130531059214909452) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 9076870019049658892302) (lf 1630403) (lf 1630403)) (lf 16040960209) (lf 109962841055278))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1098968479434702884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 9076870070726705397868) (lf 14430150867) (lf 14430150867)) (lf 2089213)) (node (node (lf 86871016292486) (lf 7527055295275178770462) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633258007) (lf 1071964473856475204) (lf 65424633258007) (lf 65424633258007)) (lf 15101321375) (lf 3522875)) (node (node (lf 12684861581) (lf 1130480481410842632) (lf 12684861581) (lf 12684861581)) (node (lf 12953559221) (lf 7674584201973245181964) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 11543273516)) (node (node (lf 12416589991) (lf 1130500273023090702) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 7674593222366639472676) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 1144019869408149568))) (node (node (node (lf 10134560903) (lf 13691846732) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 1130533259983028262) (lf 1450033) (lf 1450033)) (lf 1098999269653250196) (lf 3514795)) (node (node (lf 1946329093) (lf 7527082324569524437036) (lf 1946329093) (lf 1946329093)) (node (lf 100617327796375) (lf 1130531063778312272) (lf 100617327796375) (lf 100617327796375)) (lf 1990885) (lf 3342663)) (node (node (lf 15101075615) (lf 1130512367248523272) (lf 15101075615) (lf 15101075615)) (node (lf 8523341879) (lf 8781316789903305113614) (lf 8523341879) (lf 8523341879)) (lf 16040943787) (lf 1736771)) (node (node (lf 1044931881714614408) (lf 1107970730014720014) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455598217) (lf 8560226089090658467876) (lf 114912455598217) (lf 114912455598217)) (lf 139104664330421) (lf 112160655638556)))) (node (node (node (node (lf 1138821) (lf 95669054717996) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 747682760361295894) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 8781695110963702595632) (lf 112713566560397) (lf 112713566560397)) (lf 1144050111280365750)) (node (node (lf 13624270987) (lf 16913170556) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 1130534360165761072) (lf 16308936883) (lf 16308936883)) (lf 2056413) (lf 3440927)) (node (node (lf 118209782145171) (lf 117659421753390) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 1108015261108060268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15906709733) (lf 3244397)) (node (node (lf 15369347237) (lf 1130494775330652172) (lf 15369347237) (lf 15369347237)) (node (lf 175926223011888) (lf 1044936278150021134) (lf 175926223011888) (lf 175926223011888)) (lf 69826438324271) (lf 109962102816798))) (node (node (node (lf 4630585349) (lf 14362722350) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 882795697320525860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 1108015263054217324) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675216444)) (node (node (lf 918820095354028164) (lf 954868684588318748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 138004682702958) (lf 134702591025301) (lf 134702591025301)) (lf 15101305037) (lf 3506479)) (node (node (lf 237595) (lf 14228717646) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 7674584199774221926408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986864231) (lf 3359103)) (node (node (lf 11745419399) (lf 1130534357749841932) (lf 11745419399) (lf 11745419399)) (node (lf 11953940561512599404548) (lf 7674584206371291693076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1958065) (lf 107214061289518))) (node (node (node (lf 1105927) (lf 14362787894) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 792724804284579878) (lf 131403384971431) (lf 131403384971431)) (lf 14430134419) (lf 17114603713)) (node (node (lf 783713206178758790) (lf 900819991635869726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578662) (lf 1107993270875504708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843423) (lf 3440961)) (node (node (lf 10551816850382935736334) (lf 1130485978969063432) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 9002803818478277361676) (lf 16980091061) (lf 16980091061)) (lf 1908841) (lf 12080930868)) (node (node (lf 15637733513) (lf 891797947900542990) (lf 15637733513) (lf 15637733513)) (node (lf 127008023060679) (lf 7674638258362913259556) (lf 127008023060679) (lf 127008023060679)) (lf 16577880243) (lf 139651399835774))) (node (node (node (lf 11208351879) (lf 1835208) (lf 11208351879) (lf 11208351879)) (node (lf 167130062790702) (lf 1130537658029604902) (lf 167130062790702) (lf 167130062790702)) (lf 135804653068487) (lf 3227913)) (node (node (lf 117108525670547) (lf 1135017068803883052) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1130534362313244752) (lf 135801968320663) (lf 135801968320663)) (lf 1892547) (lf 3178833)) (node (node (lf 123158188507292) (lf 1130531058946473992) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575607) (lf 8781325797102559870990) (lf 12953575607) (lf 12953575607)) (lf 68726792478797) (lf 1835171)) (node (node (lf 1400875) (lf 747682760227078164) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 9076734923155465437220) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135041812513849524) (lf 15033663516)))) (node (node (node (node (lf 1204359) (lf 112161729380396) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 882790749182656534) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 936856486981271620) (lf 130306155323533) (lf 130306155323533)) (lf 974965)) (node (node (lf 42333143932939) (lf 17047404670) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 1130538758212337712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056415) (lf 3227941)) (node (node (lf 118209782145159) (lf 9371810780636921724982) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 1130537662861443182) (lf 1548443) (lf 1548443)) (lf 16443613413) (lf 3342703)) (node (node (lf 99517413499013) (lf 138001058463756) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 8781532962685419290638) (lf 1581245) (lf 1581245)) (lf 13503516619794991923246) (lf 878297596391964716))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 936838892849070116) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 9076861041537218084932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9335178535360133824700)) (node (node (lf 918828892453707908) (lf 1144024266984898588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 891820488761327684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832738461) (lf 3309873)) (node (node (lf 1269907) (lf 139652339662974) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 8781289767206029213708) (lf 4362575901) (lf 4362575901)) (lf 7986798631) (lf 3473791)) (node (node (lf 15503515783) (lf 1130538755796418572) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 9076590799171296296980) (lf 112713432342661) (lf 112713432342661)) (lf 1941713) (lf 918833290969448500))) (node (node (node (lf 4764803079) (lf 13423345728) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 1130511269750145062) (lf 131403384938639) (lf 131403384938639)) (lf 134705007206597) (lf 1843393)) (node (node (lf 14161191059) (lf 123158725378078) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1130531063107223622) (lf 101717107957927) (lf 101717107957927)) (lf 876645) (lf 3195205)) (node (node (lf 12819095703) (lf 1130494775062216712) (lf 12819095703) (lf 12819095703)) (node (lf 9298023808193998979228) (lf 1062950676525318156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1908965) (lf 12885450816)) (node (node (lf 12416491657) (lf 1044920335231418382) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 9002803831672416895012) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389566579) (lf 1144026466477916236))) (node (node (node (lf 13356032135) (lf 14228750412) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 138001058758704) (lf 11879702701) (lf 11879702701)) (lf 1108007568553951430) (lf 3244301)) (node (node (lf 117110136348821) (lf 7084369475098456277038) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 1130533264412213352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 319523) (lf 1130534357481406472) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7674584203072756809742) (lf 12819292319) (lf 12819292319)) (lf 13429720636300764741676) (lf 16912449603)) (node (node (lf 7181033515) (lf 1130500273425743892) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249731208) (lf 7305703377987562766374) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023543) (lf 95668115193886)))) (node (node (node (node (lf 1335435) (lf 15033794604) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1062934734277804054) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1044949475108126800) (lf 130306960629901) (lf 130306960629901)) (lf 1024123)) (node (node (lf 95118293049483) (lf 900806797361922076) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950764785700) (lf 138001998348358) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1728667) (lf 3211559)) (node (node (lf 963870385950048390) (lf 1144024268729729078) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 5460866824533992112136) (lf 1564827) (lf 1564827)) (lf 16443547813) (lf 3187075)) (node (node (lf 1368103) (lf 1130512367516958732) (lf 1368103) (lf 1368103)) (node (lf 1581233) (lf 9002947934765865107470) (lf 1581233) (lf 1581233)) (lf 140203773452463) (lf 918828892922937388))) (node (node (node (lf 11074084997) (lf 14228553780) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 1062939682415673380) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085556937) (lf 9076843033735778336848) (lf 123709085556937) (lf 123709085556937)) (lf 14093884496544902398014)) (node (node (lf 9961593105863866925062) (lf 9372080982320913285148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 1044942876092203076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6375989279) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 137997836312584) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 7231790286609372577804) (lf 8389107765) (lf 8389107765)) (lf 15638257831) (lf 10469531676)) (node (node (lf 11879637157) (lf 1130493675953225742) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 7674584207470803320854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1712305) (lf 109963377139766))) (node (node (node (lf 2617434119) (lf 14362869824) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 1130517866820010022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 990909030104334484) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 900815594528817196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1130534361642156102) (lf 135802505339063) (lf 135802505339063)) (lf 843843) (lf 3162439)) (node (node (lf 14966841503) (lf 138001058430984) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 9076861010750892507148) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 13691805772)) (node (node (lf 15637881009) (lf 1071941932995690510) (lf 15637881009) (lf 15637881009)) (node (lf 128107132035271) (lf 7674728330355460833316) (lf 128107132035271) (lf 128107132035271)) (lf 68727329300533) (lf 1144052854756982908))) (node (node (node (lf 13490004101) (lf 139651667968076) (lf 13490004101) (lf 13490004101)) (node (lf 1450157) (lf 1130512369932877872) (lf 1450157) (lf 1450157)) (lf 1108007568553853078) (lf 3375389)) (node (node (lf 954862087519248530) (lf 9371765740242601426990) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639157) (lf 1130537662458789992) (lf 12416639157) (lf 12416639157)) (lf 7047258181) (lf 3309923)) (node (node (lf 1400995) (lf 1130538755527983112) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 8781397854696597929998) (lf 17114325151) (lf 17114325151)) (lf 15906676941) (lf 878297595318222876)) (node (node (lf 11745452171) (lf 936833944576983060) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 9076861025044543668262) (lf 15772246155) (lf 15772246155)) (lf 8523800631) (lf 13423067166))))))
set_option maxRecDepth 524288 in
private def p24595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6c5df8baf02860abc2fa447389b2135423986728dfb1c8437e84e0946f116c15785f08b6b021c064421f8086050c044821f01590f0e1e186710df21a8c0d485a30b6a28dc5f54d778b462faa6bac5c70c6617aa6b3cbe71ace35ac5e38055078619b439086d719660f6c5ef8a39874235ca51bc23b179d0f0e29e83a7147228dc03d81270252009c0178d45177e2ebc5ef83db0a260f0c1e083d5088e11642078471094935ce01783b09ae3080419743d387b60f4a67dccfb0dad359e6b38be69adf05dc29c81aa9adb2f1c6b5c1cd17b5359e5ed8d67039a2f1a6b3cbe302b235845ed8d671ad3077c5e74d6797b60b9429c817700ae0e8c0948baf079a327c37281550df22ddc3518d65847206a236fc237019d05665f1853902ee015c5f78d5d0dca1b7c37c871f0d4619ac0d5807b05860b2c0948027005e35145df8baf17be050c0698c9f016e047c0ac845508ed358e3728d57035135860938bbe9abf050c02180b69abb0e8c29a4d5b82522eba6acc7270dc1355e37c86a29aab13cc2d0400799ce1c0a002c073178e01d45f1853900da2ddc0008005000e08e46a9c1a90d4a11ce36486e70799046e0158baf01a600bc5ef8d45004e28e451b814301fa115422c83b3015e022c25284730235354611d81a88a1313cc2f5447f874214241d8447d88fa124c23f4d4f80ee328a6a6c44708f5352e2e3851d09ed35061658d409a930e640b54d478c362f6c1578bec9a8b00b40148b468a6b14d41e6411b82b2046a17cc6f90ce10bde17b831b05f1350e01d8d249a8305dc1604d3f8d4219ee38d867a9a7b00440068118858314b402f81aa857b01c41e9412185820c4c15e411d8242005c08e45f581a603ea2f7c5f509ce17ba38cc43f095e10aa355c7190d5534ee290819c9a730bbc17281e49a6f11542524d35810e02b2699c5c70bd934c62e3851d0bd934be16f82db065d06f61bb837b037934b61d28521033a03b407b802501420f125c9c37505e1046e069811a971f2e3c30d8b9298a7091c3108c529a571b24385418782ea00c410c81869a53171c68c4d27810e0312692c0870161348e06980870049348631286230cb1347e0be8d1d8a9206f2606cc0d0c36302268dc3a5095a12bc1e246c7861e1b4c36346bf8e3a1afa68cc5410c86183a68bc60f0c1a0bbc23c4d15810e02ba689c139026602ba688c4490ba5343e04380c69a1b05fc0fd802499e7015c6794d0b803213da684c53907970e8c1e54c338c3630ca683c3a300c60f32682c28b065d340e0be854509ed3406066866a99ff08e44154cfd907e1774447469580f61a5467dc7210cd91ad638d86b499f315440d48cf7819a1c0a37ac6f90de933c638f86b099db33b4678807a99eb339c3774cf387460f2c03d86df19e31c7c3354cd3802e334a677c1f904b5173627b86270b9a1292676c3a30dbe0f32675c35d070d33a619c862c875f0e841d74b3f806200e459f43c987460f22673c71f0dbd339624884a30845338e0ba81868c5b187c3164ce180ce02022e4c6270b91337e1d084ff075d17262e484a4816f034c07e40b38166003c05b4cdd89660ecc2114cdb82620d940838150999704c41b480bb02a5197e1ae8cca82070d0c2ba863081ff03fc00881028cbb002c32f865c99b3159420043d780ea0f5a33ec71d0cf90f5e1d384750a8e0f5a66bc37d0c892e9e2938529174d115e280818688a7114c22b84a499ab055408d8cd3803a031a668c293065d333e14582f29993055466480c4999b012c0804ccb86720e2a613cc1f0c32309a664c01d023532b60998cac998f034c08f4b95972a18645c746458c4a1912662c3a502f601340124cc387b632ca389c71f0e2533064f089df094932fe290804d07811b6e37c86da997b055408c801d018932ee39086949973055406546118b8e184265bc299060932d61ef8cb38a7a32aa658c0d5065d1cde02482b502011a6e0aa87368ccb199434d40938272024a657c08f018d32b62528319029532ae1d383d299470e9c6514ca9831a0092653c58d04c11cde063801d02311bae39b86ea994b18940de85450a921912651c54b07a532860be81bc993f034c08c4c9d81ea03bc0124c9b83f2098264cc4b308bd325e1d383d6992b0e9c2a583d6992705f42a581bc992312bc21f8422991f1b6433bc71b0ced1c3e38d870e991b16dc2dc85b118111c9e39086d68d531c9c3544c8b8db61be434c4c898dae1c843824c87826a04e40634c858bba0cfc31747298d7a1c743944c8383f20972640c4e30c1d31fe1c6872a98fb02542b68c7498f715043074c73867a31ca63cc2fb0646099263bc17f03020cba63ac1f90461315e30f8c5698e7187c25585dd0c5d31c662d838898df1b34340c7270d0131b662d838698d7062c634c34b0455319e19c833511dd1aee39386ba98cb03842ea846098c70a2c630c1f906960cba62fc12f095604fa62ec61f0bba0e1c3168c5b8e4a1b3262cc86901761ffa62bc4ab0c5d1b4634980cd8e3e1a72065c0cb002a0332334c6690da1315631084bd0c81314e62986408e6f1c6439b4c538e6e1ab638c86ac98a3034c0124c4f888e1182392c7270e49313603280c698971b2c345c7310d151bee39c86918df61a42397c7310e5d1a1e1a5822c8ccf0e2c1c7c72f0e621b2a1c6c6670d0d0c1e1c783070719) (q (ReplayFast.packedGroup 6 0xdd463c4cf786460bea66cc407075d33561d784d50795332e0b287e4991332242394cc999ee11ca65fc6cb071132f6045840f0751329623984ff006e324e3828c858e4e368262bc52b07952fbe02d8d9697db14b40d44be59a8a2dda5f1c40719bd2f1e5e38b3e96eb2de45ba843117c92f7e5df853917b708e45e34b79885e10b45bc4bcf817e34fc0d44bc78dce35cc0d447318a7a0f52390c53719d91c7e2a48d168e3b05ec696471b8086351a380c52d19a91bfe2988d628df301b465e46f780da332234dc06d0d351bce0be8ca4879b0e941e646e580a2365a369c0551ac914d61d28d4a88af018c29a43ad82ea115a081c61f020504fe097813e829f04c40a741538262054a0c2c175030906260ba8188828304bc0a0413d825e04f21d0c3a1075905460988150834b05dc0d241a982ee06a20d3c177034d18fe310863e8c7b188431e46c98c3e3212317c61f0c5d18c630f86308c83188432046898da61a22144c6c90511198e36486628ce71b2433946618df21982362c6f90dc91af638e86bc890f1cc424346b98e361bca33ac7210ce9002e38f800a89c31c04270465b8dfe1382243c6f7090d0c3e362830e85131ae4144400b8cb6002a330c6610015198e331800a977f14e4031842f07952ebe02e8d8496ef018c6b742bd874e0af20dec17d03792dc60bd8d3a968f189c68841878a0e061a59fc0631a112cbe01a8b3e87530ea466c4717897e332a06fc13701bd174e31385d2840b05fc1024401875210020a5c133029506760bd819c877f0e941df43c5874a0f122b5c6290ad50f561d383d4852f060414b4161826a058231bc6230c6d1c2e1a28c5687830e941e046d78a8e3632352c07719251a761d28cbe8c7301740318b70879b10541e0423586460c741794005800a2f8c1e68063178e01745bb86e1046a019c31c869b022a06b406546398dc200145f183cd00ba2ddc59782348c23111c23b4005846a001430c861b17b62fbc5f682c188ea151c1728610846b0b045ed422f845e0c5411a42c18dc2072c16043b187ba32aa160cbbf0dc200145e3817700be0f340358bdb024a2ebc1d882c10d4a1b243858d99000a0f3429686e107ba2f7c239c4ff0aa10ec600286e100be0f340ee8bcf0a5a05dc16182cb17de0ec45bb823903521a94364870b0e2e151c31c43b1879a1b8401e806b000a14b40bb808107ba2f7c27f85510e0a1c0c390871f0dae1a74239800509fe0e840438b4700660ec26ccccab000a151c6cc4da7806e356a6a3c14301f600740564beb8a8632aa1e6c3cd17c61b840028bdb0c32186c5f78bed03960b942e38beb178d0f365df83cd024a2eba1e6cbbf17c600146d48bc70a6a2fbc1e684f909fa13fc5f68bdf08b6171c6a385f0879b2f8c002852b07460f3437286f90e12369a6d4cda917b50bb61768dab82ae046226dc51909b5318e1ba8c629b53072c3704da7800a367629585509ae71b243524d5387fa109a5f5c6e1000a34645f58d5303ba2f3a6a9c1770a560e8c11d8d5299f301940404cd582ee08ec67c4cc799ee1542597c06719a9001e00385508dc31b846638d9d165d356e1d084ff07611b865ed8b2f000a2f8c1d1852b00ae0f3437087210dae186c5f68129175e001430c8bef146e2f7c27f8d729a6f31bc1c24cc797b62cbc00286190c362fbc5f685c71a6e2f1c2968055024e2efc17286111a32151c5f58be31ac62ddc0368cc71ab536961d183cc9a6f1524171861088b3116469b4da382ee09140d44da187420ec20d5c1770355367e27e85509ac705dc6c282451ac53476039817d05de34726bac5171ae936760028127177e11d46cc4639800a186c5f685c71a32183c5f586390a4e165426b85509b37050c07d4d998c322fba6a8c1771aa1365e2968d649b2b01c464b4d9389fe36462938550946f171c28e8a369b1f15842524671805e1c2437c867100f5325603b8c949a5719cc695855089b334ac339446f88de13626c6c3a700ea11d41ea4d8b827636261c1816a8e1b1c8438646798e3e19e238ac71b0e2935de10a8505081635da6c3ccf104d935fe067823704d935ae0bb8d7e9ac31a94364871697cf07fc12d46c38082020208dc7310d860c3a002c11b000a01ac59780751ac100165f38bdb03c200126b4c4031ad900165f3811b17c635ac5e38539165e2f6c6c38d6900da2ddc0278d650d3a1c7c335800500f535960bb8d649b0f35845974d858a6210d41e54467807a0202231c4630916119a08dc11b165e2f9c0f08bda9b070f2c33dc0bf0cf61b8a6c0c49b092a11da6bfc1a904de33c6678869c9afb0c5412d4d7b8076020226dc3a5008e136a6bcc30302d50a8e15382a3065d35de2ad85769adb050c0574d67828605aa6abc4ef09e2009229ac3a3059614d46b78d459aae1b925f4c1551a1d140e1d3850f008e0f6c26dc41d0781106e20d840f0949136623484a488e706a41e9c23701910f0e0a18043015d046e5f3811b1acd056602b8d5c8237136c26a83d3023635ac5e380550785046e08d81591ad9046e5f183d31ad62f1c5ed847317be0e9402b84f903be2f3c26c807b024e009c6a28bbf083a046c1e044d989b6135433886f90d4606a411d8d7688e7015c017847300f50f4e5f4850517be0e9426c853d07a513665f1805717d2140c5f6847300f6049c09480271a8a) (ReplayFast.packedGroup 6 0x3144621821f17e614046238527177634ac05f4bbb87a62cd4027805300a22f0c5f48ba4817f02fc2fac3d300f62cd227cc043028617d414c8de31b41087e05f83d3166a087c5d2805100f6087c5d28cf51876311c6288c430a4e19ac17c8d3f0e261c2460984730aa230dc26b84f91b860f342188c40843f087c5dd8cf5187601c468783d3166a048c702421f87a62cd40228cf518760e9c0bd821f174a01c4043802501a62f0c02980bf00f619ac0668c511886032411b8bed1c49087e02280bf1bbe087c6094ddf87a62cd40288c4718a2310c293823d00f619bc17c86b50e1209b42398551040e30dc27e8b71056a312210fcb13161e088c0a1821f0e360ac41528df5065e2f0c1c8815702d534fe1e98b3500a231446218c470cd603340df8bff179f09145f640bf99ea30ec6288c43188e0f4c59a8001004e000c016802f00562fcc61b8bbb1bbe38345d28bcf037e2ffc12280bf1a7e2fb25e7cc4718a2310c2938c13179e38965ff8e21838230ba706c521079a021c0388e0d04461702706c71d0159377e67a8c3b07a62cd40178c37005a2fcc29083cd188200ac5dd8c4708622e940438071198a034c5e183d3024e2cd21e6c3d9079935b60a180d31ad30aac07d4cf5988e3144621852719ea011c0218c37194a2eea67ac3d3166a015c6238c511886149c67a8ba50dfe10d45ff8cf318a20f4c59a802d1ad22fcc0df85c09ad3314462183d3166a00b4017802b17e630dc5dd8521082a0f1422d8dde99eb021c1e98b3500ae311c6288c430a4e35a4017802b186e2eec6b68403082a31042168cf49ad3021c1e98b351ad230dc7068c41082a35b470dc129177538361e98b35188e314462185271c19001e293842d000d35a60438c51188613fc623852707a62cd470d8da7075e35a45dd4e1b80ae375c36a45138a260f941e64c51988e386c61d853107a62cd402b8e071826388461b851318a22ffc11d8bc70352310435183e505f20f34711c07b00522d7a1e6c047079938866238e1b187614c41e98b3500ae00bc6764e1f9bae19aa70dc3d3166a386c6eac0551ba9386e6fc8e1b00e20f4c59a8e1f005e330c61b4e1f9c0e304c6238e1b1bf6310403883a707a62cd403d866d0cd619bc39380cd0d6a35445ff817d1c422d7c04380431c3e00940698bc29c4332cc1ed8c371c2207145f94e1f820a311c7038c131aa22ffc0be8e1b00e214f41d380870086387c65080250522073417a81bd019d35462998d509c3f010c7038c131c3608dc13682071c3b050c69a4e1b9c0e304c62383d3166a2e946178e1b019a385c0e68bfe9c3730bc70c83d3166a0144335807a9c330f4c59a802d03b22fca70bc5330da5385603a8cb29c2714341d74dfb8a7a37ea6ffc533005237fa708c50d19b1383e29880291c1b10b46794e0b85160bd2704c06d1ba1381e0ef8c2e9c0b05545e14e0382aa01b46874df99bf22eea700c53300aa37fe122807b1bfb34040d44dfb87be0af26fcc3d302522cd26fac3d3166a048c61782ab1775001e00383ca9be301940438dd09bcf00c41088ce29bcb0d2c63a4de38dba19940c443d387a630ec6fa8de317e630bc280852b03962ffc03185511bb31c0c6ebcce71b4937565ff8c51839a30ba1e9cdd518260f4c0138041007e00ec61b8bf316be08446f943d387a6375c5d283a700ce37945ff8ce107ba0f8c1f08c371886310427f852d0aa232243828b5f0e4e021c6ec8da717e62eec0bd8c509baf0f4c05c8ce107c6310c6eb8de687a737c45af803b1bf230ec03583d318860f8c04043d39bf230ec03583d31be22d7c01d8de517fe375c0404df997860f4c5d28de700b23754609853917b72f6c6d243d39be22d7c5e18df91bce37d45f983d318760f741f18c37188614b46ec43d380be021c03285391b4a1b9c6b983d29bf337c45af8df780ca35ea6fac1d7185d37ce2868ce3191636826f8cdd5182637945ff8c2f03ae07845f98c431bdf00c410885010a5a37b61d68deb997637a638285509bcf2ffc6f2c1cb185d378e62181e1185d378618e82309baf0f746eb4ddf8c3631226eec18917e5376e00e81009bb300e428085510e0a1c9c65d83af19c6100c1038d428497092c2da4dd7986e2e942158c131bab07746174cc980723682215c52d19911096212848d08552f1e29c8063047610b45e34dd3806e0e826e8c53900c603341e9c3d30351352e2c285c08dc714ac1e586e319ce1ae43818d4a9b9f095c6e6c5451941372e012810b018932266448be299ab0ddc17a46ef88a2173c06f406180c2369221dc033080e10ec37886ef0e4e339c66a467b80ba2ebc11e867a9b930a2c15b4dc7849e0cba6e2c20109ed33d667a83ca9b8708f42cb4dc188b60f126dfc42f1105323e28280850066085404e8c8f075d36f622e81009b770e3c3204db98a86325a6dbc2af08b936d6256845e97bf016c5ef4db3895a1292664ccc917dd36c6673870308e536be27d85509b5b12bc2104da98abe14d267accf50875366607880de97c700cc5f14d4b887615442018d4a9b2f13fc3804d8d86220bea6c2c0410a260f025e7c239179d35be0208d6380d602026a5c4f90781351e14680de9a8b13541d74d3b88be126c2114d2d8d721b621dfc3c1077e1474230473180d61cc268bc4cd02c134461fe80929a1328cc51a84a498f3))) (q (ReplayFast.packedGroup 6 0xe9c4ce8e5d80c61c023cbc13702721e5c3ca80249cb7084c4c44e598382265272bcc871301395604c81409ca715e42bf84f69ca3146428b845c9c9f31c431842cd86b60b341c48e4d8d7e1b3a725c6290aca1292724c17f02fa096a723c441076e0fda722c10d02260092721c44708bd0ad615a82628bcb07fc13045e18bc2179427b4e4187ee0fbc29e8c969c7f154c1e783ec9c7b029c0a544958936125423d4e3b84f606b412f4e398ac2100271bc3a90949087619a82690439098e28f819c84bf098c18e825e843b07c410e4e35835a0bda11ac23504b938ce2ee89329c57113c06f4e2986da13043204cb381c232ca653c2af0bd91ab62e786ac8d5f02e46534247848e1a44357429f850e0a7a081c4a7020519860dc8b928cb7198432d4e258b0215ec27b4e2386c218fa70dc18b056d386614582ba9c1b12542134c6d98da18ba704c1b305e1381e26085f49bf30e1c62d86309bbb126c2134729867e1ca43174dd78d7e1a3a6eac7250c5d35b622384789967175415d4c498bfe246a61dc0e1024130de0378024985f0abc2f74c1386da18fc5ffc6fb02a52f0e2c9864096bf03a409f47298e520a8259ac2bf064608b239bc4bd0be91cc61b882608beb0d9c2ff863e85370a6c08d43d388021292121c1ad04b5085e2868de6830b0f8c39840bf8486085c61781df18261cdc0c283d3166a02fc2fa8c4900f619bc35a827104222d7c043866b19ce07345ff8c370be230ec29c80611c122f0a0c2c0bf048630dc2f88c3b042e30bc0e68bff0a72077c6098737189217d41e98b35070601ec336866b197603345bb81a9058609a465b81848e6f1cdc10b4c49842e38646174c438a7206a261bc559042d2fce34a8de68e6f2fcc0ec8c2e8beb085c1e98dd51669085e1e98b35042e2fcc2fa80551c4917d66fc8c2f042e2fcc0248c4307a62cd40e081d105562ffc609852d0e6e1c0c3838709019a1ad417c81ab05860c141c185f5005e32ca39bcc43042e2fcc0e08bff0a5a310c10b8bf307a62cd42398551186e13f4624845b0e6e034c7144cb3986e2dc410382708d5b035414b424b80de373a10bc24307a6060c10b806f0496079a187c501005a19b43358cbb019a0eb40c48bed067607c4187424b8b5e02fa10bc3d3166a310c3568c3b0a56015c1258b5f162232cc5ff82171bae1a4a659c3d3166a015c5888e0d18252c4601686951c61092e1e981830486092c05f46ad8306090c05f83d300e21ab45af824b810e092c0f3825701911ab662180bf048601c41e98b35005a060c35682671c6207b40f386991b9e0be4170807b00a62f0a356c3d3166a00b460986ad0d320be461781c717fe2c3602a807a8d5b304c711821798860f4c59a802d075a082c10b8501031202fc12180b90b1a2c34588852d198e0c3e296805517da06ac1438363048e1ab41874c418a0215425d2c02d00aa32122f8c07117d5090e61783d3166a2e940288c41186e00bc03d866b019a17c45ff82431aca06ac60982c31966310c27f8d6d07320c126b6cc2f07a62cd45d28051188230dc017807b0cda32ec6fc829905563772659c5f117fe0f4c59a8ba500a2310461b802f00f619ac06682431aca381c609424387a62cd45d28051188230dc017807b0cda1c9c26a8da0847f1404016852d00a219b43358cbb019a0eb40c486e517da06ac143833b047e090c353c11b0d4e0872620cc411c562d7c6fc804b07a62cd45d2805100f6049c0168bc3185e35b45f94c418be22ffc1e98b35174a19ac0668c4118861b947198c131c3630ba620c66b19ce38ac5af85f117fe2e941e98b350a2631045df8c3b07b632ca719c2f90e1217c45ff8e2d8a5a1542715cc2f0be22ffc1e98b35174a01447158c430a5a377c33580cd03560b0c3698c131bf20e6430d8305055e3122715c3d3166a38ac61d85f117fe14e45d280511c3e377a715c3db07a62cd4659ccb300ea38a60938bc29c4300ac6d04d59996e062259fcd59167d386e28081d117e5371e2868cc88be30f4c59a8ba51c1a014471485f1187633d471045f18be238b47198b5f008e0f4c59a861b189214741e2845b1c352c4e2388c968be302fc2a28e2d07a62cd45898b0f1c560ecc1da8e350cda32ec30d8c2f189207045f9802d0a02062414c85ef0be2191c31a84f30b96168412a8dc69c6b0f4c59a807b005a3882719cc1307a62cd4014807b0cda32ec7108e318a02379a717c521009a0f12716c3d3166a30dc01784ff190b01ec642866c9c4338845f943a981160ea2715c077017e15146554e29817e16a46214e278d9a0e226fac6b504d933d6295802d18a314045dd42058ace0812623c02d00f502fe6238c51188602fc5af8cf517e638146098df51c472ffc706c1c7185d381628085271bd6379a6fac3d3166a01541e98b35188e314462180bf16be33d45f98de38a022fa26efc02900a201ea67accf517860f4c59a8c471c422ffc02a80bf16be37fc5d28ddf0cd603346288c4317da08dc65c4ddf99ea2f0c1e98b351bbe01540288bff174a30bc170869a9bbf0f4c59a80bf1c4533d61e98b35017e2d7c014805300f630bc67a8bf307a62cd462380530cd603340e881c1182635445ff4d3f805201ea5f4c02917d133d66288c430a020f4c59a8053017e2d7c0148c4717d3149c5ddcd2b00f5087e20183ae817f) (q (ReplayFast.packedGroup 6 0x266472d8989013626940f0899481370eb434c86db1ab5025e29880970136012409489848137025c2988027026604d472d89890a0e026c34b86b51b1209c204dce5b19c6262204bc16f0a62009c18b8329046233c404b86b301361c443a3cc8713ad1c4602b84fb0a562eea04dc0570746085401380850e22283455f804d009628ec5008175030e1a4c34b800b0cee038c04d471189f614ac6958dde8d67009c3a3821515aa1c4434f86b304da08dc3c3804b13fa1e7c4e78bef14b2048c2a28ca1143227fe1708a9c8f0f128c24884290f122ada388c4fb094604dc24c8491093e04e43938cbb030e34246628711156d1d1e25184910a8632ac1ec84290e8e321c10a878913951d1e0288a0d157e1d1c11c8bed1a02377a3a3c051157e295427d8bf30f0e28ba04bccf1042a14c418b83290462128c248842719f610247378ae5009a00140ba8e310d261a5c35a826d046e1e7c4e98051004e04cc40b87e10e8e102473780970096002c07189fe942f273c50b8a5899f7085418b83290462128c2488427102d33c62d4816e914b04cc07488a4991f33ec03d4a2b827204d450bc257019d28362058c8e91c3102440b47a58f4a013402089508f4b258401f8a2e8f13102c40b416f86520c7c0b7870f990e098236fca17153209ae1708d3c82df14c436f8e5b0f1209ac0b789510e1e1e94511470f8dbe09ac0b789510a621e24013870f194223840e68a2a91c3009c4a881ed14760b84506805300f6149c27d8d2a8e1f14942a5853f146628ec02b84fb177505be47085310dbe1e242ad8e5b0a0e061c34b870f0aee102435a8cf104e204e409a816f019e274a0b7c383026604d4269816e91c309ac29886df0f12396c0138989128a141c6718693019a23844c680551aa123864c48507004e338c65d87051b22399c4d2426b8a621b7c3c48e5b11c226242838027026604d467186970d6a1e7c4c0823d1b1209aa470c491094614c40208429062e0ca411886df0f12396c09c813511c2061c34b870f0d6a35dc67880c5139533c611e826c91c3010409c8135145e102c470823d018a26f23c4ca430a0e26b40c386990db61e24020804b12ea04a450347a9819e33023c4c9ad004e2b1c388c40b075d1b7e2988317065208c425181370266124409c8cc5009210a436f8ac7135a281c2058215114a064407488e68dbf14c401f8139026e331401386df042a1c444b0878914aa1e9611d853300aa1e5e1368cf103511e2609c8137198a1e1e0e08a988e23102c2828d770e221d2636d83ae8dbf012401f8139026e33144cc8945130a141436f8e5913191b7e11d853300aa06a434f87271c4114c618b8329046204dc18f81390dbe1e1c0bd8183198a395c01287490a62085473089ad131a397c12e823b134a1dfe2ac87a88a630e9c24884a308520ca4099831f13522c145618ad90a620974532823b0f5a02643bf45318a6200cc0e181c512e22bd402b84d980f613642394749862e0ca41188787027204dc0bd874900491e1e36f8317065208c409b831f02721e1c3d2878904ba05f40128e5b0e911e2672d8139026a1e5c3c48b05047a03144ed47898f2e04e409a80cf026e04e4736817d004a0e943c44e5b9ce2396c4d447a58f0e1b7c18b83290462128c09b831f092204e421483a5004a05f412e879f1cda1e5c73887a5135139c61088215147d39b6736823d047229a2736c4a30932124424f89c11cd308ec660479f827204d406747878dbe0c5c1948231094604dc18f8491027204d45448991151a289c3cf821908520e94012817d04ba293c3cb8245019e271236fc317065208c42518137092204e409a86df1512264472b8a2704321e7c21483a5004a05f42788787149e39a40c38a7d0d2614e403180cd035208dc06787a3017627123cfca27043204dc09c879f0812102c5408a79074a00940be84e907820f9c1f281e69caf264454484a3026e124409c817b198a00942148a7908161d7a3eaca550472272a3d2c98d1302262411c82130f2d1b7e36f84a3026e124409c87a5042608544c4817b198a009421483a7133a16b473789a10faa10bc72b4e659a0201ea3d2c317065208c473286df1cda12442518429190e1e923d0c35f07111e7e09b81390f3e1e840124e6f9cde102420289989cdf26842058aba8f4b0ca409b831f027204d412d87970f1200943d187871cde1e7a3c4c1350f4a1e843c48e6f8176272c20589809cdb0c5c1948231026e04e41d2874500491b7e09b813913521b7c012817b147e084418b832904621d12734ccab1b430f741ed81e68dbf0c5c19482311cca29944d48139026a0e941d38ac315b200cc29c80631b4228fc108850d19c61b7c3494da194ca0e9c56c80630a720e945618033027204d46d08af503b625c403d866b0dbf03346b286de9b4329941d38ad9074a2b0c01984ff1cd21b6c6d04e6980c614e409c81350d462fbc36fc1a90dbe276a732c137027205f40128e65135239a451f8e6b83822aa2734c2110e91399624884a3074a10a41d38e610426141c3d08e651332267401c8e69134a14ac6f64e698922128c1d2842904261e847328e67839a2652732c3a5081610242d68aba9cc716ac55f4e619cc208543a44e619cb2262272fc9ad135213ec18b83290462264409b831f0272263412e823b0f2e084c4c4817b004a) (ReplayFast.packedGroup 6 0x26f429c842f010a08e46c1474d863e0ca412d813702720104012874b0b4a39b23a3c42f13791c3e51789cb14aa0844217823911c519de43387e501322052214cc870652025c2518491074a108c06788e1063e10a221dc0cf013a238404b84a3065204dc18f8491027205ec662803f084600941d58c870853096c21486771cda168c38789c114aa10bc02e843a8e1f14e411c89cb1912275a33bc7ad0f5e101c21789ca885326344c0842f04721eba1d5c3a7133a1d7c55b40cf990e29744d0809d11c20ca409b8317063e04e412d89d304721d343a58025007e08ac0028211101d027647083ab019e19dc214809c8cdf128c1948499063e124424f8139026a09743d4409d826e04e44d2896d15ca2b5401480570cde02741088a3b198a2afc1d0c3a10ceb19b403d43a18e4e0e8204ec9a512da2b9456a866f00ae00a403d866d0cea02743a3466f80ae00a409b8139026a101c55f8cc51476084403d8bf30cde135435a8cf3085e35fc4eb4677875619dc214896d0f3e04e409b83a702fa0094025870e8f3f23841d580cf085219dc55f8139026e0e9c0be8025004e26945728a1b147607045524677812e19dc2d1879f12aa033c4a2867711c20ca409b8317063e04e412e89750476241466283db0456254410888de920b25a44a284a30922108c4b084070ab224123cfc8e10cee025c3cf898d00aa28044cc807b0cd603346a885a3135928063cf898d00aa238409b8139198a28044c48d2b1359280633b85a3012d1e7e47080cf0cee025c3cf85a300520e9c09b8139140205ec01280491916015403d866d0cd61c9c0668d5115da2b1c50384071ba5322e5008139026e0e9c0bd8025009227be09489ee940300a45008a5d14aa288c50dc21719163842500c02900aa01ec336866b197603346a88a43042e2b1a3cfccc30cef033c1d588e1026e04e44d2896d15ca298468080550052101c03d866d0cd61c9c06683af09aa1b4c0d4879f13ad033e1d588e1194e19dc4d28af912da00a40678a011436298402a8d2b9cca354250dc3a7026e04e40be80250096012455f8a3b042e1a6417c8ddf0e8d28061d5867712da1c3e0948a00819f0eac33b8ca706520c7c56a870f019d09ae1358a1a819f0eac33b8ca715f223844d28139026a25e406789d69a032afc67dccc503cd33d64c68a6914b225e44e04999805200bc4cc4cf1826604d40b6495d839a2572368c6d10351329e2d38096931300b40148988962b012415a4ab1819a1b4c4eb4a1983b225724ffca1913fe04623cfc2370f3d2a6655b8a4b145d29d6279858a89b300bc26c4a4b80ae33d24f4cbe3080e1b6435cc6b9087925e6042867b886a19ea1d5c8e1012e04dc09c83ab12f225144b08cc512a238144f1c5a512e925e64708097026e04e430d861912f2331452589e913622ac45238b111c0a01540288b1514da278c1718dce949726d45258b111c0a01540288b1914e228ac4f349e99aea116c2e38139026e331428c8317064a18cc2f682b7026e04d4093812913d225f6172811892f3124424f8a991596329c56743ab812e0eac30d861914ea124424f895d12f225f4653c5171aea171c3198ca708bd29d604b89fd0e4e1c146c986190c360eac248849f14ea1174728845f0b4a2c6455685c70c66329a53ac0970b4a2c646ba8b14941b015c6d249fd805e356a479c55f1a0523864708a7491cf134c0b648e188522a1409b813511c2046417286191529238650888e111e6239c4f9c1370266124424f80fd1b6e03ea479ca1108522a1430c8a95024a27cc51b861b1521238650888e1007a239e09289f291c328440938958914b13fc2808a79009a289a3d2c41307811d7e203875e8f1304dc09c8d568e9313ac2c546778b66025a298c66509c110a62d880978a62025c2148a790082256402586768853025c4c88a890a6210a410c8a27007e01244ac8677825227ca214c49109460eac214809713222a242058531062e0ca41188677009229d43a489f3055a229447347498756124424f846511e519de04b8991151214c40138a27081614141d786dd0cca061a0b7c7490d31025e2988027012e05bc561867712e200fc72d8df3147d1e1e20388168cef025c298816f1586009c4d48677147e026e024809a8d6707645544677842e1a6417c86b315ea19dc56c805700f51ace10b869905f2377c03d8e0513b60154582879f04ae299233bc2170d321b6c17c8ddf1c22276c6fd8ae884e3026c4b8416f808225c4025809b8252281204bc531062e0ca411884a3092205bc04b809b042a19dc02084290f1209c43d286b307d60f8455f8787156d1e2624f8491008200f422f84a30852026c10a8789081623ca3c4c041042a1e943c48e6f11d51e265f58ab71cc61e1e28388e08cef14c40b7809701361e1c3c48beb12ca19dc20587a50a0e061c65d87050b5636744b64677812e14c418b83290462026c3c48215004e27f43d281870d2e19dc04e8c8712910276042809c93fb128c24883ab085223aa3c4c531012e026c3c384a3092227f41d5840b08521e224fec7a512c2141c1f283d912da2594470c52b1bd6061a3c4c531012e0c5c1948231013608546438949141a1e223c3c215062e0ca411884a309221e1a3c4c961077623ca3c3c42711c225a2359ce6f102d09c610a87888137009c4a28041007e)))) (q (q (ReplayFast.packedGroup 6 0x1e240568249004a0af41038a6502f6276c51f805b048a00e4359416f8a262bd40628ae90fa62b0c27f813302721e94407840304e202b41038223147e00e40b7480f826604e405782718076010c13847d3808e105468947a5818a2ba43e984151586100c2898af50f4a35ec4b847a589fe00bc3d283ae8fa70ca418b8133027202bc059804504591e960178057191d144e0628ae910d232d456c8c8713b610d42d58b0489bf03145748513158600bc09980b30806384a124c137027205f403b8024818b092406289a908720ca418b878309bd1e8e01d80ae8f0704cc09a8d4915511b4628680390d2b1a5467146b38da2338a26fc22d094604cc2488139016602b4187c0470841092606289a90872128c09b84910272011412480c5135201140998139061e287c26f87a2861f0c3c56c8e6b14ca03144d48329063e1acc4ed842f0f062a2412d8cfe8f07011409981390f051e8e5448783844602b2359c065024e25c226fc30f15b239ac532806d17be276a187ce6b14ca03144d480450872128c0998491027201c44ed830f1586108405a8223151210ac3a6430f80e201ac4b8804f13b639ac53280c5135201143598af51552074454482390dca1a8435186b505f209b403d820700562dc41558a04849333142108d12818b025426f89db04920314532424984920c3c3a6c6b315e90c3e3a689710052015403d866b19ce19b4393824909be276c09b81390a5a2f8c5618cc500e2369456c42498e9a25c401484df128204b451f878315ea14041248a6500aa2fa403d8b11061d092626f89db012a031609c813500de025c12480c48f07137c4ed80950f0629940e4806f01391e0e51f878315860ca404a831704661d344b88055005210e42518491012a109c099807b0cd6339c33b83db15b214e46d247838e9a25c40148a1b1c222a2436e81c90ce62c34532474d89be203c4ed44df8872128c2488095084e04dc09c84df12e21e0c218842f160a2b641d3854300d61d346558ac3080e01fc3ae80248e9b01ac020874d07ba13a41e0478389be25c424c849f0f0601ac033847911051e0e26f89710872128c2488095084e1e0c561840710e91e0e04a8329026e0c5c09981390e9a33143c187d3046602643d144df8872128c2488095084e0ca418b813309be238404e823100ee1e9456c48e191c22aa2471c127143d23860e384df810a014453284df143e00a46ef866b001608e454480291552077c57a81d1118228fa26fca65005201446ef866d0cd61c9c6738bbf15b2238406681ab0586137a470c4d50a5a14dc57a8b0f0dae0f6c66c8ac289bf19ac6738137026a2efc56c80750231002e0bb8679019a06a40d280bd09be042400548c18a5a31423d2c42f0f4920ae2608152901f019464347d5824e28823d6c4ab068a18c23d5c7170f53312c1c447a58fd2206404c88748f0f04cc09a816a8ebf130470386fb19b51b6e3c38a19013a1d7c4a4806f0f4a013c4b8894500e225944aa853912a2061c34980cd0db51e963c3894512b21e941088a1912a11e963c3809d0ebe2524037895512b2013c3cf85a38b4625d23cfc23b1b0e35423c3c09d0ebe25244a28787046e1df23c3c94900de25644b6878703d51e5e16588fa8f0f25240378955009e01c44b2853903521a8435a878712e21a7c65d8e3112a2146c0068133026a1e5c1038d7903391e5e4a4806f12aa013c03889650a721e5a3bec13501951d7e4ac809d0ebe259403b895504720c7c05c832904b6251418b877d046225c410a880e8efb1df44ac809d0ebe259403b895504720c7c05c832904b6168c2d9897512d210c4415477d813a1d7c4b2895900ee255411c804f026604d44b6852d0ef91e1e10a826c8efb36246b5475f878e027424c849f0ebe255403984790efa36fc4b4477d813a1d7c4aa80730932127c1e38479128a25641948317026a1df411e89750b4e08c44b88215118202ec47a477d8ebe25543be81af01391df604e80730932127c1e38479105d1d7e04e89590a72013c5ed470f826e04cc01589891ad2261236dc135035208dc065469998b220a204ec09d026604d447344238a3201041f387a4819f0e740b5409d813a033c21181cb1541108e2518491013a033c0be874d084623841948137062e04cc09c8699039e070c11586db074e009403f86768db71b6c55f8a3b0067101c01982110a1a05be0b78ce28db7128c24c8491093e1b6c5f18c890dba14ac3328e311a111b6e55b8a2f0a5638c42808dea8d33027406781cb13291a5e71886399bea1a5a21dcab7085a2b1a067cc87019d10a61ee85f08757128c24c8491093e26741088d08819f0c5c194843b0456033c04e88e1012e1c3c1d58e6d0b4610a410886391c621a6436d875f17c61f523afc7450e9918e64eb823914c110a6511823913790eae470870f063e0ca412d8429062e10ec115809d02660eac27887950efa084404c8a330f560ec467243ab819e0c7c194825b085202742518137092204e43a68423075618e4012474d826e04e41d2804100491c3e18f832904b610a404e88e1133a26344c08239074e04dc09c86390e96009231cc07f105110a606788e106520c7c643825b085226344c0842f19fd10a618f8329190e096c2518429062e10ec11580cf013a238404b84910e9a108c387863904221e1a31cca230c72) (q (ReplayFast.packedGroup 6 0xb40158249018a146420e83c5016a08a44f5845b0c36291a062ca2f13f6146c114819d055607aa001c09b00f2002c099813900060314013802f005a06dc21c81c9083a0ad20e4c133027202d411483a3145d06de10b800a818b01e40058133027206dc11180af012e02b40e4820704521b7406286e08393100c66f81c8844706dc111866d00f6013c11f42238016128c09984990922127c09c872719760eac1cc8cdf080602d4103822904450eae21c807900160e8e1fa84da8733002c0998139056b2a6411480ac836f00340238045073206dc20182b50e4e337c54c4399808a003425184990922127c10382b51976088e1d682231a110ad633a823f827204d402b805500a2285a0dbc13301650426201841d19be29e2062c6650759000e04d8137026a03140be81090006088c56e8527036e364c38482f900f6013c02989fe836f002c09b8139156e0e940238025036e013c628422380ae14ac67642179a26072620b841d1575000e0be800b026e04cc09c8001004e000c017802d005607240db867b025a01bc01283a5153227ec11482b5016a2b2c20b84fd000e2aea0dbc4a302661264248849f027234240db8ab6839304cc09c8ac7036e290a096c1330272272c0db89bc8213031404d800b026604e40968109004e0722096c06f190d0316194831f04ba031402a812d14fa2a3437f877d13890726017802d14f2289c0dbc41d045202d20b7c00d190d04b6062805506520c7c12e809b012a04b40b78943036e0034013804500f6290c11f866e836f002c04b816f15ba128c24c8491093e04d45768bdf019633020b7c52d00aa002c099813904763544380879f0d421a8c26b84ff040e1c5417c859700f6009c05a8417083a10ec55d40c5813601e400581330272296453480571496288c28d8229008a07ac0ce80b5055a105c5368a5d09fa001a04dc09d009e03140b7806f00da026c0e481b7131a296450780290a5601ec3358ce700c106de04e816f00de026c06281c900da085c4cc8029005626444ce81b7135a261472e84fd132a28dc4d84217813a01b4027807b0cd603345f682170476049c5084217813a01b43ea41c9813a013c54289a514c22be40148d2a836f261c4c68457136905be06281b702de29f404e804f013626744e78add1bfe33d40e08a9c82df0274027800d039205bc014807b0cd6339c04e852b009e36920b7c52b1302387c0b789948393002c54289d7134a25e42d28af8836f031404e804f131201ec3368cbb036e2b5453e83ab075a28ca0dbc09d009e262403d866b19ce06dc2958cf3042e292c0e4421780f2002c2d38a4b0e8e1b820dbc09d00f2079c0db804f1312002c03d866b19ce19b465d8019150a28ec4d289d7042e2fcc4bc8d5d157e142c57c8b011b522bf20e4c9bd175e290a084ca7d138a2a145468527086a33ca062c09d00f201dc0f3809d00e201dc027800d00f2002c0f581090b4e03140e48a8d149e27146ff8990839307244ef89d71382365c4e541c982de19ac17c80cd0e1206cc3728e1715f106ce5308a691b262952062c3d90189042604e8077063e01c4194825b021201dc038809b1cda20a41e8882e82df01ec6ef870e82130274038807700ea00640058a4f138a2a144c88a11150214b40148e011bbe2a34336866b05f2157c2a18727019a1c245f18d4114f22a5429a8d9f15210316209869c813716940054097882e344a005c00b018a2ba404b897107c22b641f58af50a5604dc09a809b0daa339c0308619143e2c3c033897d1551026e0848ac30136371c51f409791c6002c03c809702120fcc56c80571586026c51f850d00722e9403d86d114ca19b410380730e4e072426f809c812f0424561809b147e143401c8133026a04a45028127143e2aa40b5807509f20e6404b409b82de00fc04d897082df1d340b7897103ae2aa20b7c17b026e04e40b78ad9074e009403a88e282df002c03c854f02120f1c1f941098212281402580c515d2002c1f28af502de186c584416f8212281409b813308b603f2084c0c515d2002c1f3812912e1002e0b7800b00ee2b641d18073143e01bc4ed84d512e2088c561804f018a2ba409a87d3135200a46ef80850ffe1d6433681b30cba0424424400b89aa25c40b7800b13b601b4471400b94ca13544b8813504462b0c0b7804f018a2ba40058a1f00ea2b6429c87d3135200a46ef8cf30ffe19ac05d80cd0351002e53284d512e2088c561816f009e031457481350fa626a40148ddf010a19ac62c800a89ab05bc1d7c499093e01ac033847910d9088e0b7822300d225c40178783151201dc56c804f001a0ca418b8133027201ec33687271976144c26a852b075e2bd420181c5147e08b467180b51cb5144e0b7822300ee2b6403789db00d225c4017804f00f619ac6738baf160a0be438480c515d216ac2398af484471e0c0b7822312e200bc3598a8914ca25c42898ad88d671e0c5448a6502de0ca418f807113b6096c11c88288a27013c29c8127143e01b44ed82719cca1b4a111ca650f062a240b7832909320c7c24f806500d6019c4ed825b08f208e4484416f82de1e0c04b416f8a262bd40628ae90fa62b0c0b78ad917d62c1411180271ab6031457487d315861c9c3828d928447144c57a80c515d205bc56c8beb160a149c1d387d3158613fc09b81330272) (ReplayFast.packedGroup 6 0x1b341c547d58e4a18c23e9c137051a3182355c4ab068a1aac09f471d81861c723d7c0f31c791aae63f870a8d0b087435586848f4b11046a54789829202ac71b478381da03cc012477d897e336a3acc3b30849054e62581528e9b0d2c19182a504551bce07b817280df3474379806f0391092e12586f300e6058236fc323062a0ca436f474786460c5415c471d8182009238ac28d00491c3e1a58c6118ee0a3c27b44f989660ecc27c845c848f1c5c1b482468e0312dc0a546ff8baa0afa372c1af0186097a132c1ff04c91b8602383f68dbf31dc6e2832e8db7375c09146d98c322e2236ac18b03cd1ad6147832e8d670ee42f485228d431ea466d469d808e0f1233dc01d023d19d61fb83ed00d6325a339c3b3084119be266837f0c8919b607b814a8cbb0d6c63845b38cd20e222d5c59d0b4f156413d85c08b470d4405582308b2f0ddc19745138696062c13f8b348a071cb4334830689f3126c21044df869603dc055814a89ab0a2c66a4199869609dc0cc849983f208b2248c5990b3613da21dc52d1b5d10e6025871c848709dc12143eb8982304a1f3c33d16bd0a2602a8bce82f305e414442ef86820bba169c4c105a5085e1a2821687cb00e470943e180c6310a01bc03708fd0f2e2a18b12875f0ce462e43ab8c3230ca0dbc51b036d02d628e80b484930e9c12443a387d236121ccc04d16e10c7e1b6868b0e5e130416981510bee041423d42ef8952395216ac0f502950b4e1b6863e856b0d1425586810e4a04fc659870a84df06b45c9426b848613dc313828f18c1090e0d8859b190508fe1ba824284470c8c189818b0459087e12e8261010e30da10bc4ab028107261bf8d16836f0114114819c8367103420c84a482df145c479412385aa0c2c16940c580aa2fb205ac04b1b81025e09b8139042d013e03180068017331c0d4400380160ca418f8003024625640b78949009e25a404b80c512aa096c11c81b3016a241a0d9c4310b4502d6001812312b205bc4a480c512aa08e418f832904b602d44b283a7012e002c09b8139036e06cc0bd802507a2243a0d9c003024602d44b280970db6002c281831f02de0ca4062825b12b225244aa8239036e06cc4f981e28367124424f81b2836f25644a4895504720c7c194825b0db6140c248849f008606ce22f890c818b000c091895d012d02d604b81230006013c4b4816f129225645ef895d12a9025e0918003009e25a40b789490db6002c4b6809712ca0fd4217805d0a56136c1e58db112c1025e0018123009e25b44ac816f12921b6c005813302720e9c04b824912aa08e42158bef12c21a8420e86b5016a081c136409792da256436d800d008e25841fb842b19462552027c00b02de0ca418f804f0b4e0982027c003024606cc4ae81b302fa025c001812302de25244ac86db001625b40278975047a149c0db8965074e0924062804312c232944a641b7826e04e41e384350f5e241c012804707e506ce001812302de2524005895500b606cc4b286ff0b4e25d20d9c9550db6256406285a712c225d46cb85b312d9025e09180030db6002c006809682df000c09186db001605bc00680970006048c0b7807112ca01bc4aa8959001625a45e389e282df000c09181b30db5048e005816f036e048c04e41b780fa06dc1d7809c836f05bc091800a82df003401d809c825b018c37f4123826604e4056809b8b0a02ba001c00b0b62000a00dc01b1a15000e04d8003150a048c55f802f039229840db8ad5025a14e402a807b02de2ac4335412d8006072453080550136048c55f802f00f2002c096807b147619b428d8229033a1c9c0f582ad08fe2bf20dbc0030392298402a809b150a048c55f802f001604cc09c81b7001a01c409689d700f628ec336866b04521c9c06680b51aca100c6a241b7874e000c04d8137027206dc51d821782f6011401241b7813607240018a6100aa048c0db8abe8393000c04d813503920e9c1248217154a014c13542178006026c0918abf03920e9c1248045147606de28681b68393002c099813915aa072451d8229008a02b20e4c123157e143402b81b7805e3212096c123157e14340178133027201ec368866d040e1c9c10f80b48247002c023841d1a25031628c83cc809f169c00540038006026c062804f001a011c0218045025a06dc0e48a2b024613fc6498d9308e6290c503852916322ab41718d1f046e369c36c86dd0d6a19941378189070632da091c13513f6048c36f41c9808e011402183a70016085c51789fb13961404028807b0cda0be465d87090312154414e85290a4e2b2c56781c9158d085e6ad81350dba1c9c339870500f611cc02880530a5226e44f382ef1a7907262af85c70a2e340a0dbc09b018a013c006804714f222940d989c500a232120d9c1351a1d04b604d804f00860314096807b00aa27ba096c09b009e01140238013018a000c17c8709025a06cc02a88c083670be4384866d0e4e0e9c0058a550366157c2a1847f08e629b4294851714e2171c27b412d945e288c084c4ff1c59013e0628003074e026c0058137027209240db8403083a0724027807b0cda19ac39380cd0212337c5178a5502f61b9401280710259013e09b8139009e0154012817b1445072600183a7049201e40c181e6836f344c04d40c580060e9c04d8079001604cc09c8027005e))) (q (q (ReplayFast.packedGroup 6 0x2fa65f483270642070c0eb82f30d352fa60e181d303ae2f3c53b80cd14a62fbc4e44bdb8a8616825e7c1d703a629dc38181d70386076c0848aa6978715042d044238c52189c0bd83a50a4213da084c62909420cb424b848f02f6108c1d381090a4217345d7410994a6042454d442388462f0c5e3847315352f1e295852d14b52f0e314862702f60e9429084f70a822ebe30c8ab488472a7c557852b1b26154427d8a9b14a62f1c555842315452b3627f84fd15992e9602d8239001714b40054b939ac2370a5c4c5391a0d2dc631f873316bf1a044b4448d8936123422e4b4b898635b25a3c4b102952cd62568c4e966318a46c74a1194220c1a56acad5142d28fe199838891d30cdc47448f586d623d214ac295147d0f2e03a83ca862f0ca4001856d062e08c210fc9c5043d2c660368dca8e43018c3904b11869a1e0c47082be961f0b7424a48f786ce23da57ec33715f928ce09b8a3291ff0d841ae835b11fd2c261a1862e960b0d040a042f586220bd2580c8c1020523a61a088e88fab0ce43ea4afd92e2050257cc015001a02b257ac54b09ed1a7620e869c95db080c2b54ae9803a004405840d781ae03f256ec17b15b92b9625c863691d30d14474466d869a19b2563c44b158d2b0e1478ac28b2f04d42cb4add82fe08b232dc3390cb5142628b85090b152b66288851505712b561c78e22959f208c41a826910c90d3e1a785e10c6d29d62738a74956f05ec55b4acb8e9609a43a24ac7851a36623a4c4e30e912b0e2f18b46957f39442c54abb8a321702452c8a518412ade0be81e28d3b146434e4ab186360c4415f415386be054a556c15501bd2aa628e85ea952b2a543fe4aa586460c5415f4715869a04cc63b8715065d2a8627684e30bd52a7619c8c6c95331c940814a958fea09a43fb4a91966204a45d84a8d866a0ce4410467b802a19ea4e9c13513a60582222c44509010c7e223831e94cb175453242d186ca0b42544c51f0bd92a1628d819c93a70ba41974943831a250a174c2e913a52a0601d8d148e73003c39c49d381b2173c14b470186a21c020a7c12b13a6053a16ac4b506a2029416a4a7d89963532150c33305410126024822a94f30ce43184a71889a12922e6c5470b9928662718a1894db243c2ff82d18d1e1afc16845a38b0a168a168c28705a129a62768d5494cb038415048e7801e376a137c375035a0db4260826f11ce0bca530c4850c612976143835b121a393416749b9803e00644dc4a5986a60cba52ac18f045d293e0478400802f007400b80c888cb12cc252840f08c9172e2e585ec948f010c07d49ef86da27ba4a4c273035a0dd44a44a4384e606b41ba8c8291e70d844794a3f88a2174a166c287059928ee18281e49467189c14a832e945f007400880ae945700740574a23831a079a357c68b0e5e1aba510c333142d287e4b883e6943705ec0be81e4943313942d04a1194221b2a50bc3610711198e0f2866303d5283e2e3860e920b0de4482497d8a7a13da39cc00d01910c061bb897c84f306b463c423586ea06b413c8301141e1a4439c82d31c5217dc2c68234941f0c0413c836d098220ac0a880b9020a281e11f832304dd081612882048cc700fc13140eb941e281a072c0e501d6198a508c68b10551d662208758941f1a243968c72940f12ac1f34a058d9a2432500c34509561a043928a008d5f0db43574a01842e31f431849ff8a2217b24fdc04500860ada10dc33504350fc6687807100ca0fc24f9c4c106da0542415c36d105527be1c48c4b121d27ae1e783f48c5b07fc0508d10841b083431649e78baa30ea4f1c5170b15277e1b084bd07120e3c2fa49db84ba097c0ff8c4c93af163405c825e93a719f434749cf888e19861d98c988223044433049cb897a36ea479c8f30c8127160bf817d04b927066008bc904322d2a4dece2906da13045ff49b9818e39224dac0651a1d26c60d8825e935b18a46b849a9888e12cc1d9845c934b0444085802493430eac61542c786ce130416982c702a11ad631386b4840b023410247af896e0d343d7499d8b8e32042f5424b889e1292079c34d01e6092a4ccc335071526562fb854c932301d408f498d823605e60bc84e0928b0ddc4a245978516165a4c4c67d0255261e0f281ed00d2328232dc3610715068e0d181a10cb5261662d870a930310141f2497d899604540b049798a8e183a4bac5490c1d25c6637838892db07e4139822c8aa7154c2e041978696065c4a148e78bee04144734969868a317a471c36d0982238c714494986da25224b2c28b05e10e3604a838c90eb0d1425588748137026c115496180ce046226fc4b509bd257629d860e92b31a4439c82d2854b0a94197438d871a085a4a4c1f904b6320c05c858d129220aa4aac1bb04b925460f681e500d2347a4a6c0691b99252637d8e28928b044470441998b0206624a1c0a504550b4608382d08cdb12d4336494187ba11e2487c4c119b524361ad83888dff038437f406f899a0dfc0374909867218ba482c6090c8923ee25e863e8b3f167c66b480f8b0a08ba10ec21d066a1aa4407424b83220ada037c06f049619ba47ac4bd178523ce2d9873a91cf0b4c471c6fb02a123860c0871491830d8463846af9c521abc41548a58816305a43ac63118fe085a244c4891c1921b631481fd065d1c060558700901f) (ReplayFast.packedGroup 6 0x15240e08bae805f14ac02b802b0382136454d402b805e00dc0158a57018a2f1c23987050e4e00dc017802112ae00ac4fe8a56818b0e9c31484a1065a125c247817b0c3229cc2e6851f034900ae01b81d5005e00ac52d8497074a05ec290848f0c52128419685cd14e604b430a8a6e8057108c0268021006e255c0ea802f03b20f1c02b802b07ea297c371842d14d6150430c8a72805700dc017802112ae0314014802b131e27c420a80b5034b186c53740c5806e075401781d10042255c21181d90c4e188c3888a670826186c3a48a6f0daa2a2203dc6270c4a25e201bc021006e00bc03d861b12f501ee09681d4806f00dc351807b0d8a2e2203dc037019a1c0c017852d03aa189c311807b034a14841d2862909420cb424b848f02f6154427e8ae10b9a186458e407b825a0a2201bc1d50c4e188c0d2805503aa0744017807b036e35440628237051209c458b80370dee2b82138c1d503a200bc03d81b700aa0a2438482f91aa214b40d582c30c2a0f341384289959a38b2138c6270c4a2b4463d8ac8836f14b402a8a7b025a2a4c3388d9e825b189c31181a480f700bc0ea81d100f604b42968d9f152614843138623055a17cc22d812913ed04b6211870319ce04b454785430a8229fc0ac8a96825b0a244e3870319ce14841d2852d00aa06ac16180c5046e18a4250832d092e123c0bd86f91426350454b8a0d0b9a29fa03dc055005e14b40ea8d5100f604b415682ab162e282427e802b0a2904b602a8d510a420e9431484a1065a125c247817b025a2c6c2e68adf0a7234fc4d781b70c262c1a096c0551aa2189c3118615025901ee017842300aa075431386230a8209c429c8d3f00f614dc21d86150cd61b4c0db8a8913651b4e313862315122c2a335c5210c52188c156818b161626cc20e858a8a6f00bc0ea853704e101ee02a8d3f136e01ec0158a0b055606dc05f8613887614de29b87028a7319ac29bcce7171109c621185410a86189c3118ae30c2a2b840d2c2ad151104b65448b16805f07540ec81d100422a1c4b78a63025a00bc21185250a86150456b8b0308ae287413886a30da606944ec42718d8a0562017c12d03aa0764010896f14c601540e88a870c520cac1908625158200bc29b825b13b2168429282708a6f07540ec802112de04b453180550a72069435182f91a7e380c4d341a580aa0694581853703560b0c34d41a58c52189c312854118f6168416181a48a7307540ec802112de13be0938a1c834b08dc0d2412d89de07540ec802112de298c02a81d1150e2bec6a886a305f204b456083cd805e2c32096ca6300aa2a1c57d8d510d460be469f89a70d8a14cc29083cd15ae01840968a1c89df07540ec802112de298c02a81d1150e13bc57d8d510d461e7c17c820700f600bc0158ac114060aac1cc44ef83aa07440ec802115ce298c3bf84ef0a8617c421183f689df07640108ad709de108c3098721160513be0ec8ad70a7200844b7805502f613bc2a08b0308ae2874390804d12ba387c586495d80da00a401589a71a46280a390cad712de2b0401787208eff298c543862906560c84312825b13b216845ef854315ad04b65318055150e0cac190825d15f6354409686a313b20be40368d3f0b6a269a309c6270c4a183c16185bb97ca2e2229ec6290c4e0e9c4be440b874e1732165c12913e107564ae802106420c9c4af8a5303aa2a6c21182cb153e2f3c29e82f303d6108c2a18aaf0a7a2a9c29280550c26108c29e840b154d0b2e0ea8a9b08460b2c2aa8aa68597075454d84230a4a00844af8a5300aa25742a781eb05962a8c20587030e12033467382f903522efc11b89c900da16d469f8996881710ec2dc8aaa8597102c21d85bb1555075652982cb153e075455384ff0042257c29c802f0a2b01545dd41d582f6075428a855514ee294c314832b0c4e0c8427b85a904ba2abc11d877e859718a4313817b074e0b2c553851512f90b2e529895d0042257c5e78ab50a6e0c9c19082f3074e0b2c2a18aaf08e60154309c703019a06a414482370c250b2e314862702f613dc0c982ca979f189c31284750a8e18324aec02112be049c50a46f78a5a102e02a8dd88597189c311861515122aca0edc2cb1429074e5298a15153e115c55a41098c4e18944ae40378c5218945ed40218042076c0eb8aa680432f3c06681d703a618a43128a770042102c2968a1500be35040d48d51155e2ad411b8bc28043070c0e981d714ee04243828727004214942968037178d00860e981d7179e29dc066802108162fbc0d481ab046e0b0c0eb86138df22722205c1c303ae294a01bc1c3074e00fc3148627091e12740bd842309ee295c28f819314de00dc4f880d31b7900860e181d303ae2f3c53b81090e0a1c9c06686290942189c1968497091e18940bd800117d200841d3854708ea173421186130a3e0b0c2058a5708fe29ba205cbef034e08dc37b89cd08fe2792010cbe90002070c0e981d7179e29dc08487050e4e033431486250042018c5f6840b17e608ec5e18ade97e7069c16186f888170cac190825d0a82108c6ad8ab88043070c0eb8be90002074c53b81090e0a1c9c195832117e609742a0842314ae337c2a0842314ae296c02e89c300ce189c0bd81551a1e031c4c780210922102c28d8a6697e7296c02e8cb913852fb65f7806313a1)) (q (ReplayFast.packedGroup 6 0x39a202ec267007212742508021092e123c51e805d1a12290427d8267039628945d289bf0be2170202ec021000a290427d8d9d0e06339c02e89bf00ca074405f80870396374451241d180ca008452080050942123c6bd84271316102447540c584ce00cc01c802b004207442158473018a001451e8a41146a13ec6ce85c10e06079c673805d0a0a26fa062c267004218941e6850111e2079c13887050e0632ec67383ad000200b44b58967000e315c062897684e309c462085fd025a2b8a1e6caf712de2b5c28383cc88e710ac13380390c52188c28c84db0b1616942398ae712de269c56b8e0f15f511ce1d2847304ce008431386250f3623c44768e5303ce14940d88c4111be1c142c98cbb1c6226ba239c0210a1910ae010842b09b61694239850d800a254c51a898b1c1e2912239c211134e251c525899e8857099c010842b08e614345208af714962b6a286c473017e011c1338021042628f451a84fb00ae001c3718773085e26fc0f385058c52189423fc54504ae1682239c02112a6084c4b941d180560742215c69515d5074613380211a9e079a05fc021017e14f452040bf842608444d5403980420cac18c822b09b619aa019c02b004200cc51e8ae71582143405f8207007225bc36883cd00aa2b5c6a78a6280730cac1338319004208ac1038a3d0a1a00e40e58a6319c61a4c0e8872915ad07466738bbf1be2276205fc02b00662b040108a3d0a1a00e405f86290c4e123c311849d03a2162c20183e50dba19940c482990bda117414c86270c4617cc49985dd15fd07460158021147a143401c848f0c46127428b8e5115fe11fc36e86651c660622019c0bf004200cc0028abd0a1a16942948aee806702fc0e884730b4a1414019803b03960204535806508562782282c5050a4e0084298861b149114c601086270c46145c2f682af194a27b2019c021148a00cc4d74473817e074423985310b4a25da298c02112a6141627f852888e702fc0e884ff004211cc2d28a451b261c143938a3888e700ac2398a4b09fe169428285298d3e364a282cd4f15bd11ce133802103cd07460108a310a0211cc108899b0a0a295c2948963005a0742294ca57004228c4280803b174a33e44e645058a0a072c4b14505804228c4525855488e70084518850108e6258c01681d11496155452b44738656099c18c802108e608ac51885010076169456481cb14ae013c6b18ab888e711cc4b1826706560c842d281cb1592295c12e823b11bd11ce0108a31005a0eb42d28cbb15921c142938c40817f099c01580210656128418c848f0c4618941168421017e2af45188ac1158a05d4283821311de23c4475879d0ade10244cd847303ce258c096802d15a20eb429485f90a6111ce0e58d4314ae2e944e640bf805602fc24784a1084200841958267063208b428284730a5214b43ad840511d6084c526812d14491d6e579812d14bd1416010832b04ce0c64116802b147a2b9c109840511d511ce24784a1084200842398005080a219a239c5050072084c6f640bf8042290457b850d08e614a429680bf025a299a239c4730d3f1c143938cc88057073401545559a9e2ae229ec2151315077e24e848f08ba008425084971a1200145bc892e805715542d4802106560c6419081e103be16c412e822d005614f43b9879b0eb514f6010853d12ae254c4b9823b04261e543ad453d804214f45338a41047614cc02a8dfd188d14f63ad80210f361e9c109823b144900ae0ef81e1004218945288a29151e256c545853300aa156c283877f0dae2a5c015869f0c2e17fc54987cf0a2214f234fc17703561efc48f869f0bf21bf2015c1df0c4e188c17f89ff00551dfe0938a128eb7155c29e428994a22a0c5458a8f051229ea2aac75b074a127424b84770c52189c2aa85570f9613da3b9c021148a084c583475b892e1274084860d05ca11e2306c6270c4a14ec306472980d635ea390c44708b90f060a5845f08c2011c28e840f07811c461d28231045a021c654469784221a5a04bc3a5012e0272184c30907111bee47a86fb0e2d1bde19b890c8dc30cdc50b46d386de0bf470546a381ee17b234ac021000a084c541466b865619aa0eac1d515de10d44ea41b795be06dc569467186320cac010822a874b0e943b9466b804208b231cc341042a0502319c2750a3d16ce2ee83390d921ca4396830b0b65091e0f880bb048d12662c184988c2b316c3d0461386aa052a09fcc6f027d180619c890c874b0e943ad45cd8b9a10d42168b7c8b9b2ff42178b7e8a73130c23b4537898611e228fc37119dd145626484a48a170b0c30744fd89fa25a21d3c2771bc90e961d383a5088615641f644fd98fe1eb226cc5d501c21aaa26bc09510e90a262168288884700ec37044158abe158c13044138a4e2e945f7843109ae2e4a1e6c057005a1a52196c5170c6634ca17cc50b042218e46f34289967e2602138c5011b3907661a28c710f590756217842d13c107462968514836f10c44e841a58a8a168202ec05d085e315a096c6270c4a1524171860e806f180437e402b8c2e2a4a010c0210056070454f817b005600bc28f81c1025a00ac0e28036825b186c559402f8c52189c1d38af4804300ac0e08021005e257a062c5450c52189421785a104ae252a017c02b038a00bc01bc1c1154d00be015802f0846) (ReplayFast.packedGroup 6 0x11ea0f4c6070c0600aa0f1c3391bf104fe19b813f0dc1077e0708b5e83bb0d840edc3330956287a0e9c6810e4a25a4632862e83a30884113832e839f172422985f28357130c30841a7808e1a741e2851d0c6d06862b0808b0801061e1d28b10830b0e941a74175874a23820b7c3a50e2904b61d2878282130e944d240cd874a1c72062c3a50e1d02fe1d286de80db0e9410f4069874a09aa033c3a502dd01961d28e2480bf0e94248405d874a3912027c3a51ca500e61d285e0806f0e9464e4033874a3432016c3a51a0500ae1d284f6804b0e94012402780d60ec200dc0431c39001e0698d9a8003006c0038001004e189c24b8625093a1c7c5d740279a9e006e003854f000200840f480210942125c247849d005a16e42df827f006601942338df7195a109c00d86771315006e01680330002001c03284671bee294c296850118821c1465d848f094216fc2dc842700420c9c18c82b7006e009c0c4802b003500de247849d00420c9c18c82b70642188c1388ce108be2cbc17889190312076c00d8009156900ce0008007005a16bc2dc8a53004200cc5228a41137e13ec0344033939214040348aae805b000401080070a9e0792015c627091e188c24e85ed0bde147422f40098bde34c422f4007800e16f400380090002155c1d280210c52189c55b84f70a7e078a00dc021145a2acc14e89f88017008405f8a29132608645454009800e073c2d4802d09a6002c000801b064e0c84179860d021e045436b853b00ce0cac004862504ba32e4015878f0f9e1e9c37d87c880570e9419584a101260c64010822b000218a43138497091e188c193849d004a13dc01e80410a22143c56c8cad03be00ac05f88e511de03ac451402d874a002c000801b064e0c84179853b0c52189c3e6855709ed00ae1448a7e8037019c24b849d0212385423b811f00220202005c001092e0c84193849d0016042430682f11a9e11e2005c1cf093a125c23d81850002074a004c49706420c9c24e803b039e0204035806700ca0bc423c810906420c9c1788a1506560c8412d8ab5139229dc52982390f2d001e553800180020e742698d208003008400d80330002140427d80c514510006000801b000e00ac01c8033001600241618021006e38b438287031976339c1ce804f005a2932027c02100f62e2451a802d805a356201bc0330036001c01580390002002c004852d1bd2017402780330036001c01580390002002c004852d02ee00dc37e405d801618942ff87d0809f17ec00540378036001c0158039006600040058009058a0b2402e80210c3a188c31285ff1276079c1cd892506720e1c36586cd0e4a00dc13f88f0806f07cc2b88a61023500261618021144a29ac52881750a02017c2938c410012015c3828a5b00f629cc2fd86fd0ab601b2005c001006600ac00d80070072008401b8a4514d614b402a800a806f0004019801b0042149c0278055035600dc0668a290e0610ec062c5b91481013e01985270002001c00d8021144a2944280802d18821c1465d8189075a0a64103804f131e061c036c5b914cd013e003804f0001017e0108a25005a149c620870519760eb4103850103120a646f1898f009f1c6c16540378a4e002e0d580cd0e063102000c3a500ba00cc015801b000e00e4010861d12b625ac4ab897712a624fc1cd81770a5a1404620804f0e0a1c0c4b38727197603343898069129601c40368095010e002c004800100be06241d6894f06761b5c4bf8037034e090406282371a4e04542dc83d512e613c44c08b19008e258a062c61d0c4a247c48a863b0b1e0e1c37e86cb0b8a046a01bc33b001205dc0d082c9050e031401b8594818b15742ad86a6801700844a9852d18821c1465d806d00e21c0c0668501001606ac11b82c300f6349c4bf8d4102aa253a036c02112a6251c0c385b912e50176019802b0036001c01c805d03ba00845288a29151e271c2808069848a016c005405d83ba01940108a51150628a42968c4101021c14020803b0e4e29ec5f189928067006c0158a87006600ac00d800714c600e457d8021147a00b470089d900ba01b4277405d8056006c5438ae7000e00e457d8021147a298c0168e0113b20e6c250848f0b722bdc690827f04f601744d384270812086440b405d8942123c69381651a6a0c3c05940398b5e2a1c528803914fe16ec2d78a870c4e18941618c7b0c322a5a01cc0211452294429686270c4a17c42a189c700b631043818619019a2a5c28581aa806707744b74007803600ac00385af150e18640968a96800f00ac00d81c7000d00be54c86cc800f2a1c5418a8f005e29fc0108a290a02072c003805712b500be5478a870a4e05f401781cb12b600cc55d8a7a806700845148c410e0a1c9c4fe401b80ba18a41338033007214642d284db018a00ac1958627092e0c8431281cb04ba01a41df806b00ce019400d854d02c20f340e885f7118a237c485890707d6084421889a2882712ac57e41d1847a07444e143cd8042001451e8a25082626fa034c02115f629144d78def14d5017601980c50d8600ac01980c500ba099c01c832b092e0c84312806900d6019c032816104b60f3434c89dd13a226ec1ce821308ae2a541f588f0879b0cac133832104b61a644e143bf80661b0c0624271891e12741df41d18942125c247849d0472))))) (q (q (q (ReplayFast.packedGroup 6 0x68620881a086a70c6433541a3804228a20bbc177034501a60cc8068864b04cc3c4421d86ba0872166c33305990aa61b28a6c817f0cac05f429d8526174a122c1f90b4504861a9832480331d140bf818104ce00641a48add0ada000c09083930551048609081690edd04863ba826702fe05ec1a4822b012a2b742b688750e79006600c874502fe05ec133824515ba08bc343835306a2025409083af0f8a0a743c043af824202541d7835d0e7a104c3ba43af8e7a1ec414ec4ab042e1a2439686c8848b00643a28755053a0d642b685830b0a1dd4122875c8553188c52c429d8ada160c2c2875d04ce000c0bf8181053a0cbc1a883ae853b18941548775048b0ce42538e4e803309143a2817f02f6099c00c813b053a026c3e283cd0d121cb43d6856d0d0e03ac3da43cd895605fc0bd821707ce025463487b480331d140be817f003205ec13383cd0692147c1158d0f02c6026a1e6c2450e8a05f40bf8019003e099c3c0835115ba169412f825d06f6031a122c2450e890a760bd829c848b05ec14e824502760e0c1d7c02302e509160be817f04ce1cf41a88add048a169412e424584ce0f3439e835115ba05fc0bd822b015609142b6837506f60fbc1d783390fbe1d7c3e043ef8f261e443c58601094e1f5436643cd8e7a09ac1ba837d06f61d443bc875f0e810efe1be832e875f05f43d082c50d9a1f5c3ef8725074b129c53c42c5858a1e82178c2ff05e10e6e2548afc85430a1c15043258b062b72122c17d02fe091214ec35305390bce157830485e31d7c3de42a986c20d743d9412182421ed2122c37d04890a9e2ef85d909c1077e0c0817b06960ada090c7bb00471dac39e81df0eea008c0be818102f60e6c1d7812106220bcc3048778824305ec1cd81210c961f0a090c33706b62434090821880471dd43b5873d09d2004c01184f505e1077e3b5873d09d2004c01184f5054e17b407d8b3503be1f6a153cd890e7a1dac1df83cd064a0e9415382a9166a1d92192c5f7064a1f6c08a8a7c877f1cf43b58775077e0d841e6c64b0ef10efe19b838904321b342ea868112d2038459a833707121b2c397864b0fb21f7425e8e22876317541e642f18bda03ec59a81de85971f7c19282d283bf0bc416586aa80cf0bfc03341218baa1b340ef8120875f06040bd82b909b20ada1cdc361066e12ac1cd43a586c20cdc0c0817b0956086437f813e873708644f3813e858b1b2c345872f01390a6e19c865d0c5d0a2619c86150d9108664c28388841704d41d2409d9056275c7144081841602041448755013a0bfc3a8829b02e60efc10c87748537020404e82ff0ea21d1414487550416175414d87750c021b2c366868b0e4a2c242418cdb058a1d0214dc09d041608662f38764813b0a241058081013a13a427a85ed060a09ac1bc837506ee1de43a587410df61d8204ec20b01020a2404e84e902fe13d40c0816b0bda0c1431183770c6a0cba105c0810512004c011801f0762086409a82c507de0ebc3b780ad0e7a1d3c074830501f60ddc10583610ef20e6c1d2420b825e1d14009817f004605ec1058acb05921d842c6859d0ef2272c370420b870a2cf45d689f5176a1b2c105829a87df086416283b101020bfc14481730ea20efc3288774877f1804365872f0c961d8439b8778858b05943b7421984321d02122c59d04b908661d8808105120efc12283050eca05c41af876b0e9e1d1425a817b166a1c842618143028a0fbc3ba82c504310fbe099817f0c4609ac22c8d2f161d09161df834d048a1d921eac6490ef10f360708b34877f0a240b543b185121d52122c18102f603dc15f423d848a08f45fc43af86660cd43cc41e187de07841f643ad869a2d1a1d2c62506fe31da1cdc64906ad0b2e16587b8872f12f447942c5858a2b2a10cc5dd04320eba040cab71436004c00c855901010dc625c861285130e4c144434f8bba1eda187c4410ce50a261878001073a0a22192c5ff0f810c3e1cb830e84330c9410c821517ad0c965a48213169d0c3e0bf8181013a0cba178c5dd0f710a065ee8c0104222d5a04ec0130032007c09980ad0139026e1a4801302fe05ec00f828101362b72165c0e90f090b161ba89b8825701e4095429d84ee1262144c559143509ae099862306aa31da0a9c153060d088e2ce864480cf06b4667402d913617fc428401b80360d1c192802d1c35006e00d83710446019c1b8801b068e31dc01682290242145c2bd80688447088c630406783f231aa016c1f900360d1c1b8802d0e9a0c5c197402d83f200b40c58686805b0dc400d81f900861f4c135401b868e0c9c311862700420ae400d866b0a2e17ac1a3832700420adc1b8832b003608ac4fd80f104e1006e32b8347064e008415b82b90c520cac2508627091e0dc41448143003602cc130825b005a019c28e85ad08410a261a3832700420adc15c86270c460a2401e80f90bd62b640f64289868e0c9c01082b70572189c311828901e20a72144c371068e0c9c01082b90656189c31182c50bd619b40b68289059309844e280cc858b0d1c1938021056e0ae42f480fd02c60c9c01082b70572189c311816d01ee0a762f585170016207a144c0210c52189c01685a903c909c6010832b0cd608ac135c5a500d9005600a800d015d09063d481508443312c38b421f84d233aa0f9c44f021a) (q (ReplayFast.packedGroup 6 0x2074449888303ba078c3708841105e1b341a5849083c70d140f141d9912607640f7c64b112d0766186888309560d841a2812f0c3e1da40ee815f0dc21b2c10c81d9027e23cc2ed85d70ae2050407185911319078e2c988f283070d8419a88f504d2199a0c0c05f04c100e6449864b112e00e441786fb110503961b6862102621a2c39782c7023502761a3828b056a11ca01cc0d1112e00e444a80e5103a0d0c04e82670982123442f815f058a06b4427417985160bfc13740e5912a225c01c817910820cfc04e8267091a217c07281f906da0dd43578cbe82f313041cd885f02be2524427415f867217d41c7890c81cb27bc427409d813a2254068c651112502763f6818110be0cdc133809d103a07e40688a0106221b8435786ca81a30db4713409d8fda12ac0c0885f066e099c1b6862102620164345872f013a06b442788c1058e1eb40a0811a80b312ac33f87230c721eb201cc89709820db401c884100b2217c199838b0d961a2c39789f3105618fc3208105017217dc2c685ff04f2213a02cc48d00b10216077866080b300e4420889709820db43b487ed067a224c036885f07161b2c345872f13e620ac31f864100b214bc0bc830d067a0e2c366868109562a740f1821712d2156c04280e5054d01b632b88928073225c260836d01a204cc1a68893096201b444a86230ebe213c1ba828b18c626b4197881d03de07fc0b4885f060e0cd436586cd142223cc120872f0d5202e42c681050c7e17dc63c81bb0372057c01c812d0ada0afc0c1821a80db13041b6816910be196c19c89ef0d961b34427868b0e5e1c941ba828b13e618fc32081050bee163417d81b9111619b456383bb10f2040c40e81f904ee0b5403641818ebe08d442740d1912e1fb444980d102f3194444a40d18302207414c876901a2195c42f40d1861a12ac1a084c106da1884098899903c62a7436585730ae20504345872f023627cc31f864101a20b1c2e1852f02f112463288277140222521cdc27500360bf42484181869607e4139818b18d625b404a856d10ea22542c488790736060442f439b86da0e6a248c75f109d123e0b287ec891b05a444944738d1a1ccc16989f30bee04143694467876e39020e4c547192e0f5c03881c888bf111c266847a88b318241114457811600921e0c3c1094910ee265805d02c110ae0fe81fb07a50eee05080a700490a0e25a811300ba00dc1dd41f183e20a0a205c4b5189d0fbe02e8a7c87ab12e422385e701ee11821b8c44f021a03b46a343558dd610da0d3c59d1485047e1aa84b9034e0dc402580b5078a146408f430d861a1dc21d8c7250d0225a41d8870a8787130c6a6439f89560e7a15ec54705790c3618683c287770eec72143c38ca21dda0c3c3b3030e175427c848d0ada135c66e439f86c20ce409f83b104310c361cf8339061a1d0c325877b06c2059439f84ab0ece12b43b6813f0432111c632439f8eae059c186874287231754318856d09f10c36328830d0eed0c7e07b8b34861b195c1868757099e0d3c365877b0eda0c7c3b3438d86be09021a7c3390f410c3618684bf0ec50c363278757098a0ce41af82410eda1d9c08281071a9a18243a942f1899635b2165c3471a0901260a180490201091e0668160846719b407b828b069a0bfc07982b70042165c044823302122b1a119c28b05fe03cc4a2802484170bfc70c420983f20c4c148822d079a011401241e985c20b8c24a41df92e204f20c3c4b30d561c2c070872b071a34ea0c2c273047d0506186820f041234dc0a04181873a006a0bfc1ff0125004e00981e882fb004c388417b8026061a0afc013030904b6009812c8243004c205410980260422066c013019901a6009806880cb004c032405f8026017a02ec01300b9013e009804e8073004c01c4037802600da04dc0130a6900ae009802a804b004c01240818b26091a011c1251781007e09281291651004e0af808102fa05ec009834915ba0e742d881e48027007c0098172803f057c040835115ba004c00f85b114360e740b8820b0cb1007e0af81210101004e0af80810242004a00cc4c3192d004e0af8081002605a404d40138eaa004c0af808100460d441198add0ada1dd400c850314f233a4253834e802700640af8081002605fc0c0817b003e1a1c1a58c6b0ada16140ef82ff07220afc2ea80af02ca192c178830707de1b2c366872f0e4a33a416542f186061e3417887c68723057c040817b02fe1a1c2c28c6b003e0f0a0efc17f02be0204635801f0786077a00cc15f0102081c00c428386d6314a110c2210cbd09ae04c868505dd057e13d815e846702ac2c2823282bf0e7c135815f04ce1dd43aa87410e96197c365868b07a909ae135839f0ea909ae0af876f02ca008a119c17f02f60d44119415f84d60e443aa8267060e1b2c345815f0e820a0c1ba874b07ab1c5c3b0428384d60e441338755060e1b2c0af87410ede1a2c3a8890f07a9057e27884f506ee055c0af837f0c1e1d946a6876a84d70a0c135865102e50bae0c7896c859b218442882cd108500fe0f5803f03c90b9e17582e7065d104e1488e2a87cf15dc26e8550879b09dc63a411f86aa2b92006c011001a047a1d7c33314b90876134821c861f12cc18741d1804207420f9c4cb03e5088e1be8222872712b439040078086001a05fc31d017d) (ReplayFast.packedGroup 6 0xca42154451888e113c080440b8bba0a4619c834f071a0a44366430d88da0c3425243498502129218bcb2b02522eaa149c32700420ada036c64d02c62024428884311361304016806c8523120c6ea426f80960f12121c4bf02a106ee1b684c107621ccc34682d302a217dc14841a78cea0f441f6415d82ba36cc0b94045948616941398045045e06341ba831703f2290c0dd805f04de0d241218281034e0a4c2058185092219640b580cd098e1144175c4d1094906ee2c08a54808b09cc0c28087008a04cc1a8859f05d606ea022ca43008a08940c2808704e606b43d185a903cd01160c2808704e607e42cf822d008a02ba2cfc56d0b02000c0dd45978c0e167a2cac05f017e0982140c6270c5200aa10ac3111bc1084e1338281042608545a2459192b227ca1d5c9a10baa185c1d58c2c8ad7380c12f426990c2207c1348830890b13242b5438786a200cc153822a85370a6c44c433f86b6046e19f8387153a121408d429b853621422c7c6cd0ded162608c81d88507132c1418d4c8b0f0304316457d939e29944d4423d8b1a290a0ddc1f906ea09bc02f827703f20dd41378313037608f4032822c8aef0d441538c748ae70eec3ac4571809e11042134297852e20ca1c8c41d1a210c4e13b8c8285eb0c4c17a43638722240c1b189168ad7190c23d43698b920a52138c27704e10a1e1af8368833717a40cd40dd81ba0a1a1e9c3510e02052c25a8e2f045505de1b18176868304d41a04049809203fa16fc4b507a50b6e16f82da871704dc1c54271863209c21b4c36d06d2240a110c269044114be297887e841302fc2b54139827208222b7c4cd0445060613d8180833703e40cd8aa480d307e4246857b00d115762458ddc8403080413044ef80be098429a80be82df1ebc0b74217842e2c1441041d983b211e21b8c1ff1a210cee1bd83710f5e0334316843a853f1a9427742978176221a143c5d1052d00fe0f2803f1509083630d8c108217042c563403b807634d208dc28706761b3408d86bb053d046e30f86cb0d9a046c392820c8ab70c4c6c6435786ae0cba144c4a70511007e00f8ba9024e2c922aac5410055042608487168a9f38bc6d04309895a1182167c4c106be17fc1f58e2301721cd439d825f0d7e19a40cf8309059d074e1a281d28a9b0cd4580408184d202022a3c4d3183d0d2e082860907850a4608283c282830d2c0a0409f8522027a2a2c65310b10426625821e814b04b40a5409784ee0ddc1a8813503f2025a04fc0a5013e0424123454385fe2592298c34b0b2d0f361ae8a3e841307fc298414183160b4204bc09704de1604032805f12a9025e13b81f906ee0d4409983cd045a0d4c04f8097065e096c061820881cb0d8429f8339118203940a087ac8a7f1b2c02c89988a7b0d7c350453b9662162a177c2ef02061fc21b7c49106de100229ac27b0b3626c2298c3751a090dbe100825c847b008404b423b86de08f45c1823b16f9135e26b840089df13bc23b452f8fe6026441144d78ad20cba1b7cc0b17fa08e45ce42b18066135a152c2b105490b2e1b782ca84eb0f746b7418583f20612033c37500cd006e13a801a839f14740e74271864209c210cc337043101a613d806885930dec164452986ba0d841af88c883fb07ec0fe8400843f0cd410f419587fe2bb2020c1950a4601040f3409783f2025a22fc1150c12117a293c835101a02ec444451f8bfe2092074c5ef01d203fc67e8bb88a2b01041e24507854e050c71544b99a62390a16dc6050c160b6a0ecc50708f906e663d85411aa9025e0dc81d9012e0cba0ecc2930376076216dc2db0971144631285148a1f1324482450d889a06ca285c08f1c71139e2738c808a0f1134307450381fe1bba1cdc3cf073513e62a38a0e89ef07ec04944f5836a1532278c60500550a76226829c89df347423c44eb854e050c209c10f08250a76302829c89c316a40f5417d806605f2004c00908c1005669e801509c113a623e844d1a31005e00e8011002e10ea270ca2b0231137609b8cb089b71a9468f847c89b328cc1d344d7804a0a9c04944b990da00aa259c5b71c7e0192254c3ed00820fd208bc117021e028a22cc4c908b1126619c8337117d092e09b824a871f11341d340a3871e028c01240e98fd603a441f43bf8c4a07e41df449786be28fa248c565149d123e08b810f004912360c5827f0d0d11ce1178231038233da009c0130b4a19ba205c35102660cbc43681f90b410f4e7218d3108150e9e2c3857d00550e3e1c780248737182c2a642a580420a921c8c36106d623da123c37b048d0e3e0198d10867b07e4139833c8683132c060834101990e2e00e8341889e0f4a19ec35112850a9e04f82a6861b100427984eb0c1d0b460fc827704550b1e0388024854f029401240858896021213cc0db132105de0bb82ce84df189c6684177861a05da0ccc37b02c102a61bd81350b0a0d2c0fc827703320e9c35a83530152017c3e982c884d70fb42a38674848b16140558758848309dc122419784ee07e41a8837b026a066435a819700be098416480ed0fa60a3424e8aac843702ac40741f1872218ba04ec2fd013907be2188c2683c7164c0f841d980ca0822068c57504d501b61688cda807300e432588928073225c01c84bd110500e60688039100e224c2478895112601b442f81ef03b2))) (q (ReplayFast.packedGroup 6 0x212441589f30c82130c05c8433020a163463c84871a9e1112067c10b0ffe02fc067883a817f01cc0888c6710de02fc435406790de21a40b28073102a042c0c18829097a17dc3f2815f03ba2124033883a821704444384073822221bc438833900e607743f2886b01f202fe1b08a3f0d961cbc26082d3017e0e32039c11110e20ce410383830072042c3ff84c10a7a212403988290df621a2085c11110e221bc08587e5073e21aa088c65110dd042e0b2886e81f305943ff40dd93de2122067c86f06c20ce41c486cb09620d3409980010072130c06788d501ee111c1e040cf818a21aa039c2c3102a20ec0398856818b13041b6868b0e5e27cc31f80bf820a17dc1e1803880e721240008c6302661f940fc85311b1501be06e83568027072c07c81cd05c201cc0cf80bf1942071c0e0806f07ee004c193831909420cac1408519076a0ee41de851d06a6031408c8ae90016206a062c105021a017406680930166357c0b28163057e0b3200ac69d0342114c59a401385c201cc0098c9f021607340e5806f07ea044407c846b08e20fdc00a841b073a05ac1d68304802b07340e5806f07ea03e400982e100e604646698c9f021611c405f81c1038e328400a80cf003a12c45a3824b0622048a00ac01502922ba40a3824b034225b2009c10b05c207340e5806f07ea044407c846b08e20fdc0b2811f0026108c057808b05d5004e07c806f039607341fb83f508e211ac17081110216047c03980bf194206f40e3801302aa059c28c84150ca2162c0628304802703e403781cb039a0fdc1fa847108d60b84088810b023e01cc05f8ca1037a071c009800f02aa048c175401385c201cc05f81c1038e08bc07c806f039607341fb83f508e211ac088810b023e32840b2810d037a11d4009805d019a17940b386510b1a0c1409786b310ee220409d885d066e05461cb889082771fcc3f087f10a9a1f8a097c3c5158613ba08fc3b7095e106c0d98d5300b9042e17081cd039601bc1fa811101f211ac23883f700e602fc650810b076e106c08f810d00ba03341b8411f85c201cc64f801b096e052c1ca8170822304d469e82488217006c0e681cb00de03e41708073017e07040e38ca10026042c0b1810d07ea11d41fb887b113621841b08111004a0a0c19e811f103e00bc44c412388021594100411191360d840078387103e00bc2e1410b85c205c4181806c80df353c085806f0276006a037c0f9025e01bc085819f020a17dc08881230d7e1b3c0b386f710ad0446170884880df042c1708073002603e40cf810500de17dc08888cf0b22247a088c1230d821afc34886cf02220d944f98151097e24c2088c39d0dee2342085c2e100e602fc0e0801301f2067c082810b1a7a0464037801d0bee05b40bb889f116e0444455417782d20c14507817a82db235c49c891d0223130436d8cda8217332c43740bf8396004c07c81cd05c201cc0cf89eb0a96152403784cb08ee111c435406f820a046406d84770976130c46b891d19b61a3c35f85a90245004e07c82e100de072c009406f899201cc037829f01b60462009c0130b5603e408580730992165c088810d02aa071c0bb8603032207fc0b680be83230df4321826082ef21bc264837d0c8a2fac097c1ab10d5004e07c8111021a055409a810b00e6071c1be8625039a1054009851907ee04bc15181ff02db00940cd886a825f0df420a80130a320fdc28b846310d5044608583030c9605c2085c39d05c20c1207ccc9501f207340e583f50c9624d207cc1cd03960fd449a81cd03960fd4170819f020a04740b280f9126e246c45a81230d7e1b3c3708167124503e6624893681e30dec277406d80da006a073c4cb1a9a26a427c82f081c71bec442401b803605b2016c5131135006e0b987ef003613ec0758842803719340788347005a006c14582fd1b9204441498139111a042c0c88024803700b444d85bd0c4203c41a387ef025e21442e183670bea18ac25583450e661cec34087250c5e1eb42ea830300360aec40f8285042e083c363402d860620c444d85130e6a1afc39987250d021cec1b58621068e1fbc09784fb09560d144b482b50c5e039c07182850516176c2eb86c710a200b40fa81f702ed03c62e2864d113616f4070834706e604d43f78653113222344b486ab01f203c433f85d50e5e17d4428828b05720a94289883103fe044401245c58c9a226c2de80e10fde0bf4428802d0b860d9c5b8451391ea2212232c0711b710e16260838c8143218419c885106b60e14366872502e233c40b985bf111a12d433686f30a26207c081887b0f5e02842e283ef899a189423284a50bd2178c1fd802b0072181c1f745c5888e00e2289c86110a20d6c44686f302e619b419c80ab10f6129c54e8df90baa15b428945c389f622642e181728b7f218444d802d0b7d170e430864710a20d6c01683d58c8e226c2de8e230e7619a401c888d07aa28fc42145bf95aa16f625e88848b7712f456a45b786f610ea197c091065d13ee329889884ef09dc64d4213842627021f3c40909f610f437886f50e1a1c241f345af8b5e04a40928b208b5f2cec0938b1e8a6714cc6d1402380462ec22d6cb3d024a2d022d4c9390bfe2472017c335005e0e222d1c305130d167e6148c1f08122d52137ce2f057e1464137442b983230842038b568653) (q (ReplayFast.packedGroup 6 0x28cc14a82b30bdd01460108521009a071412481bf1a9e070406a81ad01c60f2c12a824f046e0f642a5802700ee0f1400b8d1b0302166464b83d708922b0c1c584a5033a00942bb8119197a081c04180fb029a2a4413686b70dea1ac433c80ef184e03c45ca8051017903c659183e7166503be2cf843d0a8d038e1ec85c081ab353c1ec81bf038a03c412b85c10a96365406a8e2f083203c412682530042013412481c10a42152c01380e301f2124c077810b033a089c26c410b851a0a9471540f98832103401084a5089a0e9c1cc82a5007503d664b8019049503c606a8e2f0382008402682490a96148435280f101ba03d420680f908de032c26584d5094a0e3c0ce40f98a96365207ac5211a9e035471780f101ba0f642a58d950d4a152c03b85b50aba1224213847b07f613c2078c6a50a9603c40878d9481e3013412480d51c5e00846a783d90a9601dc012808701ba354c6ca80e388d611c40d940dd895e005a06ac0dd08aa039c010804d0492353c1ec8521037e0714071825704a60934152819d01aa03be1248077004a023c00b80190949035606a81d10b81038e03b8021009a092407380dd08b607040e280c90a9601dc64b808f08de0eaa06ec1c10a96009c01d8021009a09242a580e700ee055407180dc81cf12b400b40e5844e0b9a06ec46116260372071c4471b2903766578452819f0d34152814a8033152c03b801881871ff441c88650552211a054cb65024a2db204fc49f093611bc23582fa80770c5c0928127164d00de1fb8066805b1024452401b8936113c27b8024801b00dc00684c7099a00b2006c0a9003610742c2806708820dec04f816515f20034720803b02c1027e033844100361074054809f044616c413540a980361074208841f00ce110409a84cb1c7e029e2bf80cf009d006e03384410036029c64a80a902c609f407180710c662be2054c01b014e3254033844106f602a426380dd01ca05840618465062634d401d846681cb0dec00680750d3636e413b40dd82ca02a600d80a701ba00b2053c06708820dec072827b0ab2170401b80a9048212dc2c380a7067610ec182814704ae059433186370cb102a600d806701ca11042ac8037079e0f440b984af084603bc13a842107fa0094056805d03e602a407385030c1d03be03384af088204d407783f700f6103c237409f813e00b2077c3cf099604d425781f308460fdc12383b5081e11ac1a440e5888216aa071cdb90aa6325a06ec4cd0392088a00dc067088209ec2ac85ab0b82166c01c801b099605540ec401b8996019c2ac827b08820dec09a8161022604341dd801b095e0fb41da840f01e2033e1408a70801b19ec00680ac814b143402740a182ca005a01bc167006d027e0b1801a812f16c4212406d87ea019a017c42b16a210145a94017805e005c00d806d04662232036c171006f006c326889b02c6202400b802f006e05e4418403780361934052889a805f00e404b80371132005c446806d003605c42b6886110a20d6c19c83890d9a1c9425a866d005e04cc22385110116027c43d8401020615a4246881e813f19b425a8133088e144404580f70f5e0fba036c09710c221441ad803711320ce400d8017111a0e2436687250cda025453c84a710f6137c40f821d1062005c00d806d02e1025e326802f913600b400d816310121d7c428402d805a207c44d8037113221844288367002e006c050817104d200bc43d806d867600e2016c89b006e226443083390b7a214429e88090c02005c00d819710621b2c397802c806f18ac2e14017911a006c01b82d506a2005c44c80cf012e129c43d870101de027c312837f099a01b441881f9019a274c2b7406d806e005c44c80cf013e006c04b84a710f61c04070806d10c2210c2ee83cd0d9a1aec150885108be00e204fc01b006e005c44c8097094e21ec38080ef00da218424180cf05aa210c199889b0b7e23cc01c8885099604542c982471061025e00b80cf003612d444c88430bba01b443089090e5a19a400d803706a204cc51085b305360f3444d80e1106213340a5809f077d005e311862b003600dc03688610c8e170c44d83610072221404b83d50bee005a04bc0370c8e226c25e862b0b8601b4430884306660374479823d1061005e22382d5096a04cc265809706ee04541808481094a005c04782c6806f00e40368861006e226c421833301c618ac44680cf0b7a132c56a85f70b8604546a640e380da00dc32c40cf80da05c201bc06d02e200e400d80cf01c6191c2668223111a12d4133859d0dca04cc223851105be03d4077803701220b22071c0cf103e01b443088430c8e22642ee833f10a2116401c40cf903e01b44188269110a03740368861043e1b2c39788f5019e226a06ec06d10c20d7442183330f562022067c06d10c2210c1ae86471132223401c845f10a2177408d406d8c9a226c0368831003602960b180e3101101b6326889b00da006c0b18235101102061a680a480cf019c0408856817f045418082f1057a29f2040c65710dd01ce5178a4680cf019c325886e80cf21cc085807306c221bc033881510d212f431f872f0a7e1f9407c8073102a21a40c188290222319c05f883b02f20372033c0670bee042c03983610c4221bc40a88690ffe12f404081311052033c3f284ab0a7e0394345872f0072) (ReplayFast.packedGroup 6 0x1ae6b38c74807b00e400b8045023a0d440fc8165096204cc2618173007a114423c847b00d61ab42838273045631d401085a5094a32bc12f417384e6005c1a88b4702ca12c44da87010986011408e81f90266097c12d83a906360c841be8507094a01ac2268c7b08f9047600b835103f2059408e805b12c209cc26180d319a62d1c12f825b06420c920b8c27303d5011606a804480af015c00b4045848201120b6c339070905a60f386a500d901c60388cae82cf023c0438c9082c7146428a415f889e14da09fc11b05de0272089c9bd159d03ae56783eb1529027600b80eb10b20274327887e813b04fc400811310fa02743af884a813b02f441e80eb10b203e43f3813f013a2002089c54501d7059c07587e7027e200419b801702261e82075c01701d621fc0af865110f9057e09f8801002e0d3c089c11310ed03ae05e883d002e0d342588133027e200431284c502c6212c1458379007221dc2238026817b03ac42c813f1002005c05e87e710ee057c43f81631096192443e840b069600e205ec877002e04fc40080eb10b20d7c0ed887d092e1b2c06280bd10fd03ae00b81690fce03ac32a887c827f04fc0b3c15910fd04fe06a801702ce21640b287e710fa12ac1b08017027e086407088770baa2cd401c4163807202f443e801710ee041c148840b0baa0c7c41e41598c96005a08dc159102600e40b188231036111c00b8649151a208408d87f5069e1b2c34588190efa12fc408838d0a1e0414242411b802e059422f811b0fc2163c408416382b2204c00b81630fea0354410834f0226206a0b1c01702c61944410416382b2204c1b0801700720ce41c4881b02361b320afc1131441056600b815f1036005c01c8159002e058c00b816903761f820b1c64f1045057e32a882082b3059c3fa414d90fa1fc404c882082970304132414987462aec28a4027805e009a09dc4af1aa5025e04b8036822b1c940818114826b061c49341318ac6024a017c32f094900b6215802d005d04be19b83350fc104a621f83b3010a0fb401b806b00fe0eec0128cdd011e0dc2093c3111af9047e216842f172101d622380e480c3114c554405b81b6258202bc4d3006d015625684b91669014e04380c9001a031a014c41d0051010e168831104ed00a62d88036800f019c02d8b2d02522eb45e48007179a00a45ec86190c2e05645e88bd70dce07341ce8d73178a0bcc1618b768053001c02d8b2d179204a45d6855917a20fcc30d8134800f016c5968127177a04a45d680d31792001c5ec847505ca2642003c05b165a289c0d1804302522eb40938bbd179201d40038b43005218645e883db07be2f2c00284070741010e02d8b2d00a6015402b8bbd178a2f345e481cd17a21864030400781a6010c003802501120a8c08f8daa80c30f5c5ec405b80b62f24033812f07d22f4403082e50c322f62030c067025e016c1618bc907ba2f341f48bd10a562ef403086e71ae6072c5bb8bc480b7019c09783dd179a04ec5d68125177a0fa45e8852b02621b9c6b981231792004c5e280630c3618645eb8bd91a522f540d4805b046e1be45b9413b9792019c09783e917a2186c30c8bd7146e2f6209aca3717ad04be091800500ce2f2c09783e317a213fc30d861917922f5c5ec82c103962ef45e2852d024a2eb4157832d17a610142a886b90e0d04c6091800507923694217842d00c62dcc5ea8bc504ae32e2097c067024607845e4412389a6005a08fc2dd0545046e0b2811587621f82089c0c50d95044625e81e282170cdc0ef40f982d2005a07ac657002d03c61a283430fc1026e6da809b061103be2e385548137150404d40cf8266033a072c32b0651016e02d853281c723fc1b140d58ca2005a061c319052502f632480168123085423940778956074a028c08f06dd013614b880a804f135c25240198daa0c1200ac54b0a4201340e28249037e00846a783d9004e170403b80d5002e346c00c80150d4a02f41e280510ac200ac64b8401053a181404885e3092a03940ce405180a2129205ecd1b192e020c01583fb0496009410183910329020e14e86050b9212541fe848e804f152c0418017002a009a041c083002e0064290804d1a3600841248d4f07b2005435280d50a9601dc1fd855f0ace392c2138c97089e0c0405183bb07320b2c0b54083802e0064290804d1a36092400a854b00ee0f140138e4b00a3111c64b40278c96168200ac0270b4a0084026824901aa009c028854b00ee005c00c8083045202cc21c8015192d020e290804d004206fc06a802700a20f140d6854b00ee067c041801d03fe0b243988c97017a19b40b540bd8bca0df40ff8731009a007416480170a420f140ce8119078617dc0618583017a214c42587fb051220da05ec3af108a0b3c3fc4083802e0064290804d1a36008412480d5004e01441e28077004a112c71c84a480a3152c03b841d081a10641b8801701ea0092013c521009a071412481bf1a9e03540718255049e014401380171a36006432b816102d6033c0ce83510461009e02880210a4201340e28249037e353c0e080e304aa093c2a5802700ee00ec152819d044a137415380fa80a3008402681c5049206fc6a781ad01c60f2c0288083083611ac13c4083809a353c1d98521038a06fc06a80e304aa093c03b8d11002e0094328818107ae)))) (q (q (ReplayFast.packedGroup 6 0x34e18080f500ce1564091806d006e005418280d3025e079c009819902d104be15682ab032a38ba08fc12306f6066421d801317cd034e099812300ce156401b89eb01ea1e1c0ac822301ce00041da80a50056087409d85b714d102de09980f502d60c043c3816501aa019c03f8227025e05841ee83b302f2169420680a71542047c18281d7030602dc069418395622a94049843a82f3019c2ac8159024608740ef81b91b010586099812f00ce056407a816b0602089c071807f00ee01f407881231c7e06040bc856d09360ff421d805d004a0c6c23d80df0bee283c07089a902c2061c07a87e103e6060c3f141f382b222f20c3c4fd030e06ae06a80f510c5061e07880d502b206ac1c4416181aa03d40ac88a709fa23f448089df122104be113806701ea05ac18080d50ab20564114821d0e9229d430781f3026e0584049849b07fe061c0fc40f181aa03d447480f1025e22c20fcc0d501ea05640fc4161826603d43c3816500ce15640918323063a0c54195820302c2009c015846b0a320fb2114c13300ce01fc18080f50f0e05940ac8123037207cc09b822901260c8c18a8203063a0cac01385a1088e138c1e28e3e8453019c0ac83ff1b020f3c2d0422780ce01fc07a816b06f610ec0ff85e504b616940e581c302e502d605a826f19990666099819883571b2c366872f0d0223ec44e89690fe5000e0998123035615b400140e782460fec2bc81de80df1274037400981ce00220c3c0e7157d05c60b8818681e70dd4079414982460522014c4170051027e24e809e824309ec2ca40dd81ba15c2020c5570081047e091811e823b007408e40cf8242033a112c5590f49088e2ac8e4682970dec0a54221848a019a10dc27f0435087e0738e50843b048c2e042198b0a060209cc0e708b901be24f806e813f122c04f40f3835a0d342a182ff051604e4079848e842f0564448421590ba1d7c447827b06720b140d6884c80d701ac08d421396de04945b34211985e067c2f7414d8b720052035c09d029a14bc2a6806a83f3027408d885d111e153444841f1897a2b5442e41ef83de2e52005c00b0235054608d885d066a05420e3c49b038d00165ba8004810304840404135925a04d449541eb81aa1f8c432882710c6217401c81a30e6623d403b41e391ea231a0eec8db018a249a084c835101a2194084811a837702ec3fe4153904e0ce429481f90fed02ee05d8826818b12fc0a983070a4e03140c4c0bb105905ce109811a808f1284251849b08362ba40238456826f01fc03e8024820315f41858a3e81af04dc03285810af60402069c0d70375030e22380d502b20074069810f139e0024061830c8007000c053411f80ee047c60d81e31845047e08f81eb183900be16c802e82db14040c441639c5e058c1174143886201da095cc05170a10bc60440bf802e313204bc0dd00560fec2b8400185020ed400040778072056406a80f502da050c04b80a102ca2204223814302b2035405f8077110e0d8419c838902561b3203bc93d093222ec4908077140905b644481dd1005050e07a885a812f0354443815911120ce41b083890d9a025c05088810257068c3f4409781aa03d40ee8361012e041419c83890d9a1c94365872f0266035407a8123100a068c6a688a10bee388c24181f102e5025e19c836107121b3c33e86cd01aa03d4091816d100a111c0d188a102e60ecc33080e1028604ac04b41c7889a071a107c1211959082613b82610bca0c54103c0b103210806546811b03ba08840fcc82d018a0e220fbc8db0aea230a0bbc1770b1107d603e806c83db2e8c5cf8b39170e27a41088b9907322dea0f5c4311715078e2168435171907860d983c481a3217404e811b105a223c06887ea80d701ac40941df81ba109a0c4cdeb0311077642d888706721e8444080c5818a1b2a0b9c8d311b223741b08339094e0e2440286cd0e4a1b2448488cd0baa06a20b0c17302c1076e2b0858a83a70ed40c041d1880e02720d2ca071786281c0d282f681af111c06b41cd84721a5a0e4c4e90375071e015805f0411071621e8d2d07c906fe13f801482cf111c0d8401583d600540f6401782ce005a0afc15f002d04ee09d8016822b045400b409b8136005a0decb4b002d04a60948016837714dc00b41b19b6a005a02ac055002d03160628016835736b400b41a9863e005a0d1c3b1002d067e1d68016833706ac00b41978726005a0cacb35002d06465a3801683031c6400b41799922005a0bbc4c3002d05ce263801682e310fc00b416589a2005a099c4cf002d04862588016823b005c247815e820304841b440f9885a303a04cc539002d01ae04c87e2808b18a431189e28077005c01d81af035a059401c80450c9625d40358c9f089a06c45078273067a14dc07c8387020200541c940f9802e00ec0d68039008a192c4ba862709e6130c12084b1071501ae00b862709e6130c120835109622d1c1c582a6808b005c01c84c3048200ec0d781ad067a0d440b2803d168e0a9c2278477008a005c0d8827300ca0d4c1928d4f0886169a022c01706a22d1c15384c3096213cc313838a807b005c2618c9f023900ee00b804501f20c1401e817104e60d440b2803b0b6201aa01dc017008a00f407c8305007609cc1a88b4709c215aa038c017098612c4099853700e2129208ec45108f5) (q (ReplayFast.packedGroup 6 0x142c680670ab2087428c800d0142006c00f801301ea1e1c06a8123079e12a4016849b1b0206840f0819f001100b609980670ab2048c4f5807d079e12a427680050b1a087428c800d0142006c00f80f50f0e059406a8061005a2e3c01781cb1329007e0338123050207541e789d08037035407a81590a4e01342c98152802704cc0338559000a163410e8519001a028407a878702ca03540918d6700960514009801b003e0f1420680a7079e27ac550805908fa17dc017814303122a54606402f81ea056409180eb170210b45c1401f8266146407a878702ca035403383b3088e14ea00dc13300ce156410e851902ca089411580750789004e0338559000a163410e800d0026012400d40138096019c2ac8b15150a0aac0314005801a019c2ac801300fa00bc00281d7003e0e64023819f162a018e0318b8e808f04cc01080f50f0e0594023824b094a0eec2238e2e80c7028407b8068803f004c00281d7005e019c03e807f001a028400f8063162a065c034406382ce01a200fc12300ce38fc00680a101ea018c6b3801e80c7056403185a109ca15942b3819d0126020200fc13300ce156409183ed1c7e03d43c3816502b22e4405485a108d6392a002c133005e019c009807f001a02840b280f5000a0f3c1ee805b003e359c0588167011601cc0348cc108d6084a039c133003e00bc006801300ce00141e783dd01ea02846b381670f0e05940ac85a11c9611ac034807302262a52039cb6b024a2d8a00fc133001a004c0338005079e0f7402d802f014205940ac801f0b4218a42b285670496024c09b401f81aa03d40ac812300c6149c0268073152a007c143820080e7300c60581d1169901be06a849b03b6087c034c1891009018e033855902462e745cb8ba113d22cda02ec1590232139c24a405b8266019c03e807f01ea1e1c0b2855902b2000c1fe83fb0b42087402781a1010602042d14005826600bc033801300fa01fc006855902460fb402c8479037a11f40af849b089a00d41dd80dd0a4a15042a4800500b617340318da50dce1b146b9870907c208ec2178c411741016e033855918722e6c6038bfb039a2d6202cc13300ce156409183ed00fa01fc07a878702ca01641d983b500b6043c2478d3901060eec09d80970b4a13d202dc13300ce01f403f80a101aa03d42ac81590232016c14f801d08ee07944ce817b06090166033855902460fb403e807f014203d401a819b1a72254408c8c9f060a2ba40cf402f8266019c009807d00fe003405080f50f0e05940ac812306a200a4017821b070e036c06c810f01ca0e0411680270b4a00cc0ea83dd15bd00be099801300520414006835100ce01f403f8079014203d43c3816501aa15640ac81230042075c0c5818f005a126c02483ed005e11d42f785cb044206c401380e106b201642938b9480b331544c48734809304cc0b2800d00ce01fc03e8021005a126c0c581d700520d4407a878707ba360417480491c5e009c06182ec809304cc00680f50f0e02ac08b81b302f100a6099806700fa01fc006816501aa00a4010818b031e00b424d84951a662504017c49b00ce04e401780ab043100be099816500ce15640fe802f003a0e2c71c8565043900be1a882a700920642016c13304960ac2014c13306a2019c03e807f02ca086c1c3801d089e057c07283cf045a38e406b4013826600340b280670ab2048c4f5806d006e0f4400a802906a2004c00d821b03ce05a417182d703d213ac6a6809101ae02d40c8401b826600341a8801300ce1564091806d006e00541e880f50f0e06340e08521003213ac16d801b08f5004e09980670ab2048c0368037002a03d43c3816508d6004c0f38a230032008416e802f091d00a600680a101aa00a40168a8d072d00b607a8159021100a607a815902121ff40dd89bc803f03d40ac8a95159e02ec4de400d826603d43c380670ab20564091816b060200b42118077001a01b401b8015060a047c0b480210556062c097841b01e200a4235821d0b1a007c1cb81ea803f03d40ac8acf003d0036099806701ea05ac0918559005a108c3c3816501aa01cc00680b3015e28bc045805906f6066408f827100d212940e7846d07550166099802d0246019c2ac8423001a02bc045807307ba03d40b5807706021e1c0b28159006a111c0cd84a5037207540db403582b20f1450c8148801b019c03e807307ba03d40b581230ab200b42118077060203540ac800d07661074071821d039206e4534894d02ae043402e8d5f01322aa4051808900de0a641d580f100ce156410e858d01aa03d40ac81d7006a2b3c25e8641072e046c39787e300b2218a01ac0670ab2048c00380d3006a04ac0b6852b0a5a2fda069c0670ab22edc30c8bb280e7019c07a816b02461564016830102ca056471f8073001a000c20883fb0b420872039c13300ce1564091802d084603d43c38165016602bc0fd808b0066129422684b3091a019c2ac812307da00b421180af011603d43c38165016600cc237816b06020354039830502ce02de2f783aa8067019c31384b306a500b609980f502d60c040b280d500ce048c069807f00fa02dc338801b006608640728c6b060a0274074802d036215ec1c580fa806704cc03380f502d6034c03e807f016e006c06a83dd08ee11e408680a30066058c63580fb0011) (ReplayFast.packedGroup 6 0x7e09980050012002c006800f010e00440da802101ea1e1c0b280670ab2111c00f84a50066065c28280450439008609980f50f0e0594033808301b90046002800901960014004800d011a021c007800b01ea1e1c0b280d500ce156409180a102aa004424e8447089a0084015846f05ee156c016803703ae08ac068402d8a9e019a015c0670ab2048c1f6803500d900a6033855902460fb40a4806c8043019c2ac8123027603742d2839a802304cc05080050012003400e800f02b605542a180fb010e002c07a878702ca035403384a508f211ec3138671079e015406e80d0801b006c064400b8036023c0644009800a006c0d6800b011e00340048024801b04cc00584a109360fe40d68375000a02e400d80d501ea019c2ac81590246004408e8413021e0f1c1e780e108f6150c03b8caf00a217dc30280a10806013c1fd802b01fe08740e9858d04a2025426e8331001a00a421b8483005a05c409e813512261a0c08586bd004100b606a80f502b222cc45f85b3115100a607a806702b21ba437686810d7619a409e88b3020222a2010c30b0af9003625e83550c79002e09981ad06ea001400d816500ce1564006801d0022047412583cf06560084063825d1b42079c05085a5000600cc540800a801b04cc0d68375000a006c07a878702ca019c2ac812300120094066808703fe05ac12e858d0b4a166c0138577001a00dc1f680130042075c252846f08d638d2009c13301ea1e1c0b280d500ce156429181e50422111c00584a4801b01dc07a8159003e0542004c0670ab2048c007807f19f600da002c133003603d43c3816500ce15640918005002600241ba81ad047e0c8c19581ff094a092c04f84a90049002609980050a6a00242d28013004e0034050801b02b2139c01681191a9a00a2016c13300ce048c2ac802d006e01fc0b28013000a14d400181590012169401384e7001a028400d801d089e092c23d831906a6327c103402d800a14d4009801f001a0284014c0d501ea056440282151121009e09980f50f0e05940e38348803f04cc07a878702ca019c1dc84470691004e09980050012166400680a10036059407a80670ab2126c250801f004e004c200838b001e046402e847b00520f741e28015013603dc18240298266126c013801b001a028400280090b3212840b280130716046423d805d01de16942bb80770b1a03d40ac819702a1009e09984a10936001400485990b4a003407a878702ca0354033855902b2048c0798375035a08fc093832303fe009c09485ef053a017c1da8523008200dc0eb848f0349007e09984a10936001400680670ab2048c1f68d8108f2007c0798185073234e200fc1330942001400485990a6a0034050801b02ca0564009838b02ed006e033855902460f440fa401380ce1564002800d025218b4120849b001216942c680a101ea048c009801b006e060403f81371ace007c0ba80df020a056440288e31121007e03381230ab200dc03f80d501ea056418285ef03ca067427383aa803703d40338559197a0edc1da8081033a28ea009c0670ab204a431682410942169406a80f504aa093c0b783050bde004c65e839902e5004e12782550b4a019c2ac8123006e06040e18137028e148c519805e8013001400680d500ce1564091821d1c76097c0d78013006e072c0e1801b0342010c004862d025202042f7811b19fa07b46128143186100260998561094202840b280090716017200dc00504be048c0338559001a087400980370386072c03f83ed035e14d405080f50f0e059406a80030036359c0a3816704120c6c19082b708de02da00dc13300ce048c2ac8013006e01fc71d8535014203540ac817f008604dc0408a75089e183c01e820e802704cc29a80f50f0e059428c8281014a00242528447089a0f1434e812100960c440c8400981aa06840ed81410075001603b80130246019c2ac80091c7e00142c6821d001a02840b280d502b2006c0b3801f000629d42848069005a00a41a6820b0c1e00ba016c0670ab2048c1f680f50f0e05944f28b9917462da42378ba7194900a606a8cfc803f002400d81670026019c0918559006e01fc71f80050b1a087400680a101aa06840cf85ef150a016c0378cfd0059006e009806702461564004803700fe38fc0d380050b1a087400680a102ca03d46b3801b0006016c1fe80811509006e09980f5001a02846b3801300ce048c2ac8009006e01fc002858d043a1e1c0b2801b032e007c47384511c7212940148983139a27644f489d480530354091843119fa2bc200fc009001a019c2ac80050b1a0874009801b032e03d40508d6702460fb471f81a70f0e059406a80ed025a007c28d802901260cac3a3846f05fe01a4017c02f00ce156436c8b84805f03d40ac8a95159e1bec3af88f8805b019c2ac8123173e2e645d189e9167100a6009812300ce15640048e3f034e00142c6821d001a0284037805d05fe2e3a00fc58b03b604c200dc0d514ea142428b86a2802704cc03381230ab2002401b807f07da38fc0d380050b1a08740068165044a15ec0148033071611d41c381d703dd002609980050b1a019c2ac821d0a320034050801b003e004c07a878702ca03540918009014a00b42528447089a1a745548065033e33f40f6811a805b14640d08e3903b607ec1e940098266))) (q (q (ReplayFast.packedGroup 5 0xecc02b83fd026d001e13d827f02b2078c0fb40058baa000413383070d961a2c033815904f614a403b824300060ce413f89a903ee185c2dd400381ea05ac0008267060e1b34392806719d20e942ea8805035226a405e88ca80030014004869b0266000c0508001088e002400281bd1a9a01ec0384003826600042238009000a03d43c3806702b205ac0aa81bd1a9a0f3c03d8a0f0c1e05744d484f3149d000600480050036059407a806700ee1a6c0058053001e000400383cf07ba000c00b8181017e125409b856d009e02842fb85cf1c560384009801509fa22ba00ac0d501ea24a2009c0f10b76085a003c13300ce000403f8079001e001400d80090016014c34d80770172035407a855902b207240af81d908fa08740128525154215242fb808d000e00fc0f2801502d6033c0cf83590025005605080c101fa006407a8159159e008a003c06700fe1a6c03b80b901ea056418281d70532005406580a101fa006456780070b59006607880f503e100560eb80f5060a01e40a589db06b22ac4009c0e100260fac4024013900a05640a7810710a9001e0338559043a001c018816d180a03e464640018266003c002801b0012002c029869b01ea1e1c033855902b2048c4f5806d006e00541118001076a0c140528097043a04ec2ae8a69051e096410280250546037a007c00b000a006c004805301ce1a6c07a80670ab20564112821908fe07242148019037d002e00480050d36006c07a878702ca035403385590016003c00680cb0e72136c043808d014200ac0168035006631ac2378305016d004647a851e801f04cc002800b00121a6c00d816501ea019c2ac81590246003c2d2859b0b32095c0e48027005a139c01b847b00fe1274227834102d60fc42bb80130326098c0eb8010801f0024002869b01ea1e1c06a80670ab20564091821d00520f3c0078037029a00b428c869d060a0934129828102820a8c0cf806b0b5d003e0338029079e156410e8237000a002c00480d502b201fc1ee800f1a4a29d4284860f0022075c00e801f00ce15640918619186a2d6c5f88c3d080e071200fc0670ab2311460a8b610d2e2fd200ec23700ce156400e86170419007630b801d003e0be404e840717c1007e03385590c362d7200ec0670ab2048c30d8c3e8023019c2ac83aa801f04cc07a878702ca01940198a708017019c2ac84910a160872004c01f000a0024005800d001e021c00881b50042007400d8cb9019600ac050802f089a11a401a806502fa08bc0e082f4806b035407a80d0805f04cc0028009001a007c00780cb0142002c0438011036a008407a878702ca0354252867101a1) (ReplayFast.packedGroup 3 0x9fc13380f502b20c1c3668725000601dc003816b001235342fb800b0b76077406281f70749002e00085b90036019c0428572801301dc133827b02b203144024007800201dc2dc827b0036048c0508009000a001c18085b502760032004c0a10002099c18386cd0e4a1a0413f80d5027d000e0008267060e1b3419c827f02b2041400180a102aa0c0403b80070346045400288ad13be22e2003c1591122099c18383390d961cbc13d80110b7500162dc827f00ce1564091830f0eb20ff421180ac8007000413383070d961cbc34585b904f603d4033855902b205ac29480770486000c4028005153a129c003830f010a)) (q (ReplayFast.packedGroup 2 0x1dc001800104f609fc13380f502b2046c0dd811110c9001600180f502b2001c0028864800f000c000827b01ea209a002c00104fe046c03b88f50e661c940038003000203d4081809d000a2172003c1ab000701dc00180d502b222740008267060e1b2c397800304f6035447a8832800704cc19c800104f6) (ReplayFast.packedGroup 0 0xe407a800104f6000c41380050142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24595 : (runProg 6 (evenMask 217) (s24595,get4 s24595 0) p24595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h60 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s24595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4775 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z6210,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R Z7638 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3012⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z4876 u8 8) u42 42) u72 72) u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u120 Z1242 120),Z6462,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2241,Z3452⟩,⟨⟨(R Z509 u76 76),Z5540,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),Z6666,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2526 49),Z3774⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z7109,Z1604,Z1604⟩,(R u120 Z2773 120),Z4146⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4811 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6278,Z1128,Z1128⟩,⟨Z1971,(R Z7707 u28 28),Z1971,Z1971⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z282,(R Z5065 u103 103),Z282,Z282⟩,⟨(R Z1330 u28 28),(R Z6502 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2325 109),Z3501⟩,⟨⟨(R Z563 u76 76),(R Z5686 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z6715,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨Z953,Z6070,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7159,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2839 u103 103),Z4336⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4832 u8 8) u43 43) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z6384,Z1161,Z1161⟩,⟨(R u120 Z2068 120),Z7810,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z340,(R Z5216 u43 43),Z340,Z340⟩,⟨Z1359,Z6548,Z1359,Z1359⟩,(R u45 Z2398 45),Z3578⟩,⟨⟨(R Z695 u16 16),Z5935,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z6920,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2612 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u84 Z1017 84),Z6118,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,(R Z7332 u28 28),Z1761,Z1761⟩,(R u120 Z2889 120),Z4506⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4854 u8 8) u48 48) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z6426,Z1198,Z1198⟩,(R Z2185 u108 108),Z3325⟩,⟨⟨Z459,Z5422,Z459,Z459⟩,⟨Z1394,Z6592,Z1394,Z1394⟩,(R u49 Z2505 49),Z3644⟩,⟨⟨Z776,Z5990,Z776,Z776⟩,⟨(R u29 Z1557 29),Z7034,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2713 113),(R (R (R Z4018 u8 8) u72 72) u103 103)⟩,⟨⟨(R u84 Z1035 84),Z6156,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1851,Z7529,Z1851,Z1851⟩,Z2979,(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4779 u8 8) u48 48) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1099,Z6220,Z1099,Z1099⟩,⟨Z1940,Z7661,Z1940,Z1940⟩,Z3044⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,Z6474,Z1278,Z1278⟩,(R u109 Z2313 109),Z3458⟩,⟨⟨Z524,(R (R Z5545 u36 36) u43 43),Z524,Z524⟩,⟨(R u29 Z1469 29),Z6678,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2530 49),Z3799⟩,⟨⟨(R Z907 u20 20),Z6046,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7116,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2780,Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z6356,Z1140,Z1140⟩,⟨Z1975,(R Z7718 u28 28),Z1975,Z1975⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z292,Z5126,Z292,Z292⟩,⟨Z1346,(R Z6514 u28 28),Z1346,Z1346⟩,(R u45 Z2338 45),Z3528⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5736 u42 42),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1496 93),Z6767,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2577 49),Z3876⟩,⟨⟨(R Z959 u20 20),Z6082,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7176,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u128 (R u120 Z2871 120) 128),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z6392,Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z7846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5234,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1378,Z6556,Z1378,Z1378⟩,(R u109 Z2420 109),Z3613⟩,⟨⟨(R u80 Z712 80),Z5958,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1528 93),Z6956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),(R Z6128 u28 28),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1786 u36 36) u43 43),(R Z7501 u28 28),(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,(R u113 Z2927 113),(R (R Z4558 u36 36) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4860 u8 8) u36 36) u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z6434,Z1203,Z1203⟩,Z2229,Z3339⟩,⟨⟨(R u12 Z471 12),Z5462,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,Z6610,Z1402,Z1402⟩,(R u113 Z2510 113),Z3682⟩,⟨⟨(R u80 Z819 80),Z5998,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1567 29),Z7050,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2726 113),(R (R (R Z4025 u8 8) u43 43) u72 72)⟩,⟨⟨(R u84 Z1039 84),Z6170,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,Z7541,Z1860,Z1860⟩,Z2992,(R (R (R Z4760 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4801 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z6246,Z1107,Z1107⟩,⟨Z1960,Z7676,Z1960,Z1960⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4888 u8 8) u42 42) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z6482,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2317 109),Z3465⟩,⟨⟨Z555,Z5586,Z555,Z555⟩,⟨(R u93 Z1484 93),Z6683,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2550 113),Z3816⟩,⟨⟨(R u84 Z923 84),Z6054,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1640 80),(R Z7124 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2804,Z4218⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4821 u8 8) u48 48) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z6364,Z1145,Z1145⟩,⟨Z1987,(R Z7727 u28 28),Z1987,Z1987⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z296 u72 72),Z5146,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,(R Z6522 u28 28),Z1350,Z1350⟩,(R u109 Z2359 109),Z3545⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5767 u36 36) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z6818 u28 28),Z1500,Z1500⟩,(R u49 Z2587 49),Z3881⟩,⟨⟨(R u84 Z969 84),Z6090,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7227 u28 28),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u128 (R u120 Z2877 120) 128),Z4414⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4844 u8 8) u48 48) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,Z6404,Z1190,Z1190⟩,(R u109 Z2128 109),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u1 Z420 1),(R Z5258 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1383 u28 28),Z6564,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u128 (R u80 Z2477 80) 128),Z3619⟩,⟨⟨(R Z747 u16 16),Z5974,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R Z6982 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u84 Z1026 84),Z6136,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1800,Z7506,Z1800,Z1800⟩,(R u113 Z2939 113),(R Z4587 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z6442,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,Z2233,Z3357⟩,⟨⟨Z495,(R Z5472 u36 36),Z495,Z495⟩,⟨Z1407,Z6620,Z1407,Z1407⟩,(R u113 Z2514 113),Z3690⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6010,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z7082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2743,(R (R (R Z4031 u8 8) u48 48) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6184,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z7554,Z1867,Z1867⟩,(R Z2996 u124 124),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z6258,Z1114,Z1114⟩,⟨Z1967,(R Z7692 u28 28),Z1967,Z1967⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z267,(R (R (R Z4896 u8 8) u48 48) u72 72),Z267,Z267⟩,⟨Z1307,(R Z6494 u28 28),Z1307,Z1307⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨(R Z559 u76 76),(R (R Z5665 u36 36) u42 42),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),Z6694,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨Z927,Z6062,Z927,Z927⟩,⟨(R u80 Z1649 80),Z7134,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u120 Z2817 120),Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4827 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z6372,Z1154,Z1154⟩,⟨Z2030,Z7783,Z2030,Z2030⟩,Z3211⟩,⟨⟨Z300,Z5164,Z300,Z300⟩,⟨Z1355,Z6536,Z1355,Z1355⟩,(R u109 Z2365 109),Z3561⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5782 u36 36) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z6898,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2591 49),Z3885⟩,⟨⟨Z979,Z6106,Z979,Z979⟩,⟨Z1752,(R Z7245 u28 28),Z1752,Z1752⟩,(R u128 (R u120 Z2881 120) 128),(R Z4442 u42 42)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4850 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,Z6414,Z1194,Z1194⟩,Z2180,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u65 Z446 65),(R Z5277 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6582,Z1389,Z1389⟩,(R u49 Z2493 49),Z3635⟩,⟨⟨(R u80 Z757 80),Z5982,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,Z7005,Z1553,Z1553⟩,(R u120 (R u84 Z2673 84) 120),(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨(R u84 Z1030 84),Z6148,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1845,Z7510,Z1845,Z1845⟩,Z2953,(R (R Z4622 u42 42) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4870 u8 8) u43 43) u72 72),Z141,Z141⟩,⟨(R u84 Z1232 84),Z6454,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R Z2237 u108 108),Z3382⟩,⟨⟨Z505,(R Z5525 u42 42),Z505,Z505⟩,⟨Z1411,Z6658,Z1411,Z1411⟩,Z2522,Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6018,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z7091,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2763 120),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z6192 u28 28),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z7570,Z1871,Z1871⟩,(R u60 Z3000 60),(R (R Z4771 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1088 93),Z6212,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z7648,Z1924,Z1924⟩,Z3037⟩,⟨⟨Z194,(R (R (R (R Z4877 u8 8) u43 43) u72 72) u103 103),Z194,Z194⟩,⟨(R u120 (R u84 Z1245 84) 120),Z6464,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u45 Z2297 45),Z3454⟩,⟨⟨(R Z511 u76 76),Z5541,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u84 Z1450 84),Z6668,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2527 49),Z3793⟩,⟨⟨Z883,Z6032,Z883,Z883⟩,⟨Z1606,Z7110,Z1606,Z1606⟩,(R u120 Z2775 120),(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4812 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z6350,Z1133,Z1133⟩,⟨Z1972,(R Z7708 u28 28),Z1972,Z1972⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z283,(R Z5092 u36 36),Z283,Z283⟩,⟨Z1336,(R Z6504 u28 28),Z1336,Z1336⟩,(R u109 Z2326 109),Z3505⟩,⟨⟨(R u12 Z567 12),(R (R Z5711 u36 36) u43 43),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z6720 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2574,Z3873⟩,⟨⟨Z954,Z6072,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2867 120),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4833 u8 8) u48 48) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,Z6386,Z1165,Z1165⟩,⟨(R u120 Z2073 120),Z7835,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u128 Z3242 128)⟩,⟨⟨Z343,Z5221,Z343,Z343⟩,⟨Z1360,Z6550,Z1360,Z1360⟩,(R u109 Z2409 109),Z3589⟩,⟨⟨(R u80 Z708 80),Z5939,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z6947,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u84 Z1018 84),Z6120,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,Z7390,Z1762,Z1762⟩,(R u49 Z2902 49),Z4510⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4857 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z6428,Z1199,Z1199⟩,(R Z2186 u108 108),Z3327⟩,⟨⟨(R u12 Z460 12),(R Z5423 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1395,Z6596,Z1395,Z1395⟩,(R u113 Z2506 113),Z3645⟩,⟨⟨(R u80 Z806 80),Z5992,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1564 29),Z7041,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2714 113),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨(R u84 Z1036 84),Z6158,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1854,Z7531,Z1854,Z1854⟩,Z2982,(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4782 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z6228,Z1101,Z1101⟩,⟨Z1943,Z7663,Z1943,Z1943⟩,Z3045⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4883 u8 8) u42 42) u43 43) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z6476,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2314 109),Z3460⟩,⟨⟨Z550,(R Z5550 u36 36),Z550,Z550⟩,⟨(R u29 Z1473 29),Z6680,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2531 49),Z3800⟩,⟨⟨(R u84 Z920 84),Z6048,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7119 u28 28),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2785,Z4206⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z6358 u28 28),Z1142,Z1142⟩,⟨Z1976,(R Z7720 u28 28),Z1976,Z1976⟩,Z3158⟩,⟨⟨Z293,(R Z5128 u36 36),Z293,Z293⟩,⟨Z1347,(R Z6516 u28 28),Z1347,Z1347⟩,(R u45 Z2339 45),Z3531⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5737 u42 42),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),(R Z6768 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2578 49),Z3878⟩,⟨⟨(R Z960 u20 20),Z6084,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R Z7177 u28 28),Z1712,Z1712⟩,(R u120 Z2872 120),Z4386⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,Z6394,Z1184,Z1184⟩,(R u109 Z2116 109),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5238,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1380,Z6558,Z1380,Z1380⟩,(R u109 Z2421 109),Z3614⟩,⟨⟨Z722,Z5960,Z722,Z722⟩,⟨(R u93 Z1531 93),(R Z6971 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),Z6130,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1788 u36 36),Z7502,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2928 113),(R (R Z4566 u36 36) u43 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4861 u8 8) u36 36) u42 42) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6436,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,Z2230,Z3351⟩,⟨⟨Z476,(R Z5464 u36 36),Z476,Z476⟩,⟨Z1403,Z6612,Z1403,Z1403⟩,(R u113 Z2511 113),Z3684⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6000,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z7056,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2731,(R (R (R Z4026 u8 8) u43 43) u72 72)⟩,⟨⟨(R u84 Z1040 84),Z6178,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1863,Z7542,Z1863,Z1863⟩,(R Z2993 u124 124),(R (R (R Z4761 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4802 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z6248,Z1108,Z1108⟩,⟨Z1962,Z7680,Z1962,Z1962⟩,Z3051⟩,⟨⟨Z244,(R (R (R (R Z4889 u8 8) u43 43) u48 48) u72 72),Z244,Z244⟩,⟨(R u93 Z1293 93),Z6484,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2318 109),Z3488⟩,⟨⟨Z556,Z5652,Z556,Z556⟩,⟨(R u93 Z1485 93),Z6684,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2551 113),Z3818⟩,⟨⟨(R u84 Z924 84),Z6056,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z7125 u28 28),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2807,Z4246⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4824 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z6366,Z1146,Z1146⟩,⟨Z1993,(R Z7730 u28 28),Z1993,Z1993⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z297 u72 72),Z5147,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1351,(R Z6524 u28 28),Z1351,Z1351⟩,(R u109 Z2360 109),Z3546⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5772 u36 36) u42 42),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z6834 u28 28),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2588 49),Z3882⟩,⟨⟨(R u84 Z970 84),Z6092,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1749,Z7232,Z1749,Z1749⟩,(R u120 Z2878 120),Z4418⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4847 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1191,(R Z6408 u28 28),Z1191,Z1191⟩,Z2170,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u65 Z434 65),(R Z5260 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1384 u28 28),Z6572,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u128 (R u80 Z2481 80) 128),Z3620⟩,⟨⟨(R Z748 u16 16),Z5976,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z6984 u28 28),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 Z2660 120),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),Z6138,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1814 u103 103),Z7507,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2942,(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1228 84),Z6444,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2234,Z3359⟩,⟨⟨Z502,(R Z5474 u42 42),Z502,Z502⟩,⟨Z1408,Z6624,Z1408,Z1408⟩,(R u113 Z2515 113),Z3691⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6012,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z7083,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2752,(R (R (R Z4032 u8 8) u48 48) u72 72)⟩,⟨⟨(R u29 Z1051 29),Z6186,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),Z7559,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2997,(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4806 u8 8) u42 42) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,Z6270,Z1117,Z1117⟩,⟨Z1968,(R Z7697 u28 28),Z1968,Z1968⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4897 u8 8) u48 48) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,(R Z6496 u28 28),Z1316,Z1316⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨(R Z560 u76 76),(R (R Z5666 u36 36) u43 43),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z6696,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨Z929,Z6064,Z929,Z929⟩,⟨(R u128 Z1650 128),Z7141,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u120 Z2820 120),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z6378,Z1155,Z1155⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z7789,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,Z3229⟩,⟨⟨Z320,(R Z5171 u103 103),Z320,Z320⟩,⟨Z1356,Z6538,Z1356,Z1356⟩,Z2382,Z3564⟩,⟨⟨Z671,(R Z5788 u36 36),Z671,Z671⟩,⟨(R u29 Z1505 29),Z6901,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨Z980,Z6108,Z980,Z980⟩,⟨Z1753,Z7285,Z1753,Z1753⟩,(R u120 Z2882 120),(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,Z6416,Z1195,Z1195⟩,Z2182,Z3317⟩,⟨⟨(R u65 Z447 65),Z5284,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6584,Z1390,Z1390⟩,(R u49 Z2494 49),Z3639⟩,⟨⟨(R u80 Z758 80),Z5984,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z7024,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2682 49),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z6150,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1847,(R Z7514 u28 28),Z1847,Z1847⟩,(R u60 Z2957 60),(R Z4666 u42 42)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z4871 u8 8) u48 48) u72 72),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z6456,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R Z2238 u108 108),Z3385⟩,⟨⟨(R Z506 u76 76),(R Z5526 u43 43),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1412,Z6660,Z1412,Z1412⟩,(R u49 Z2523 49),Z3763⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z7092,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2764 120),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6194,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z7601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z3003 60),(R (R Z4772 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4777 u8 8) u42 42) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1091,Z6214,Z1091,Z1091⟩,⟨Z1936,Z7654,Z1936,Z1936⟩,Z3041⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4878 u8 8) u48 48) u72 72) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z6470,Z1254,Z1254⟩,(R u45 Z2301 45),Z3455⟩,⟨⟨Z512,(R Z5542 u36 36),Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z6674,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2528 49),Z3794⟩,⟨⟨(R Z904 u20 20),Z6034,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1627 u16 16) u28 28),Z7112,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u120 Z2776 120),(R Z4162 u42 42)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4814 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z6352,Z1138,Z1138⟩,⟨Z1973,(R Z7709 u28 28),Z1973,Z1973⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z290,Z5093,Z290,Z290⟩,⟨Z1341,(R Z6510 u28 28),Z1341,Z1341⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5716 u36 36),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1494 93),Z6752,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,Z3874⟩,⟨⟨(R Z957 u20 20),Z6078,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7165,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u128 (R u120 Z2868 120) 128),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4837 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z6388,Z1167,Z1167⟩,⟨Z2083,Z7840,Z2083,Z2083⟩,Z3263⟩,⟨⟨(R Z347 u72 72),(R Z5225 u36 36),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1375,Z6552,Z1375,Z1375⟩,(R u109 Z2411 109),Z3594⟩,⟨⟨(R u80 Z709 80),Z5954,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1510 29),(R Z6948 u28 28),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2614 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u84 Z1019 84),Z6122,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1763,Z7489,Z1763,Z1763⟩,(R u49 Z2908 49),Z4546⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4858 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z6430,Z1200,Z1200⟩,Z2187,Z3328⟩,⟨⟨Z465,(R Z5433 u36 36),Z465,Z465⟩,⟨Z1396,Z6606,Z1396,Z1396⟩,(R u113 Z2507 113),Z3649⟩,⟨⟨(R u80 Z807 80),Z5994,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1565 29),(R Z7042 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2719 113),(R (R (R Z4022 u8 8) u42 42) u72 72)⟩,⟨⟨(R u84 Z1037 84),Z6160,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1856,Z7535,Z1856,Z1856⟩,Z2990,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4783 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z6238,Z1102,Z1102⟩,⟨Z1956,Z7664,Z1956,Z1956⟩,(R Z3046 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4884 u8 8) u42 42) u48 48) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z6478,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2315 109),Z3462⟩,⟨⟨Z551,(R (R Z5559 u42 42) u103 103),Z551,Z551⟩,⟨(R u29 Z1474 29),Z6681,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2532 49),Z3811⟩,⟨⟨(R u84 Z921 84),Z6050,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7120 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2787,Z4210⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4819 u8 8) u42 42) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R Z6360 u28 28),Z1143,Z1143⟩,⟨Z1983,(R Z7721 u28 28),Z1983,Z1983⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z294 u72 72),Z5129,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,(R Z6518 u28 28),Z1348,Z1348⟩,(R u109 Z2356 109),Z3540⟩,⟨⟨Z618,Z5752,Z618,Z618⟩,⟨(R u93 Z1498 93),Z6794,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨(R u84 Z967 84),Z6086,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1734 u36 36) u42 42),Z7203,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u128 (R u120 Z2874 120) 128),Z4388⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4842 u8 8) u42 42) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,Z6396,Z1186,Z1186⟩,(R u109 Z2121 109),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5239 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1381 u28 28),Z6560,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2424 109),Z3615⟩,⟨⟨Z724,Z5962,Z724,Z724⟩,⟨(R u93 Z1532 93),Z6978,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2626,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u84 Z1024 84),Z6132,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z7503,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u113 Z2933 113),(R (R Z4570 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4862 u8 8) u36 36) u43 43) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6438,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,Z2231,Z3352⟩,⟨⟨Z491,(R (R Z5465 u36 36) u103 103),Z491,Z491⟩,⟨Z1405,Z6614,Z1405,Z1405⟩,(R u113 Z2512 113),Z3688⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6006,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),(R Z7057 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2734,(R (R (R Z4027 u8 8) u43 43) u72 72)⟩,⟨⟨(R u84 Z1041 84),Z6180,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1865 u108 108),Z7543,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2994 u124 124),(R (R (R Z4762 u8 8) u43 43) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R Z6252 u28 28),Z1111,Z1111⟩,⟨Z1963,Z7685,Z1963,Z1963⟩,(R u60 Z3054 60)⟩,⟨⟨Z247,(R (R (R Z4892 u8 8) u43 43) u72 72),Z247,Z247⟩,⟨(R u93 Z1299 93),Z6486,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2319 109),Z3489⟩,⟨⟨Z557,(R Z5653 u36 36),Z557,Z557⟩,⟨(R u93 Z1486 93),Z6690,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2552 113),Z3821⟩,⟨⟨(R u84 Z925 84),(R Z6058 u28 28),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1644 80),(R Z7126 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2809 u56 56),Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4825 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,Z6368,Z1147,Z1147⟩,⟨Z1996,Z7756,Z1996,Z1996⟩,(R u128 Z3197 128)⟩,⟨⟨Z298,(R (R Z5151 u36 36) u43 43),Z298,Z298⟩,⟨Z1353,(R Z6528 u28 28),Z1353,Z1353⟩,(R u109 Z2362 109),Z3547⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z6876,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2589 49),Z3883⟩,⟨⟨(R u84 Z971 84),Z6094,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1750,Z7235,Z1750,Z1750⟩,(R u120 Z2879 120),Z4426⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4848 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z6410,Z1192,Z1192⟩,Z2171,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5270 u36 36) u42 42),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1385 u28 28),Z6578,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2490 49),Z3632⟩,⟨⟨(R u80 Z755 80),Z5978,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),(R Z6986 u28 28),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u120 (R u84 Z2661 84) 120),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u84 Z1028 84),Z6140,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1815,Z7508,Z1815,Z1815⟩,Z2946,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,(R Z6450 u28 28),Z1229,Z1229⟩,Z2235,Z3373⟩,⟨⟨Z503,(R (R Z5482 u43 43) u103 103),Z503,Z503⟩,⟨Z1409,Z6654,Z1409,Z1409⟩,(R u113 Z2519 113),Z3694⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z7086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2754,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u29 Z1056 29),Z6187,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1869 u108 108),Z7564,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2998 u124 124),(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4807 u8 8) u43 43) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z6272,Z1119,Z1119⟩,⟨Z1969,(R Z7701 u28 28),Z1969,Z1969⟩,Z3105⟩,⟨⟨(R Z270 u8 8),(R (R Z4903 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,(R Z6498 u28 28),Z1327,Z1327⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨(R Z561 u76 76),(R (R Z5667 u36 36) u48 48),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z6704,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨Z934,Z6066,Z934,Z934⟩,⟨(R u128 (R u80 Z1651 80) 128),Z7148,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u120 Z2822 120),(R Z4331 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4829 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z6380,Z1158,Z1158⟩,⟨(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),Z7805,(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z321 u8 8),(R Z5177 u42 42),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,Z6540,Z1357,Z1357⟩,(R u45 Z2396 45),Z3566⟩,⟨⟨(R Z692 u16 16),(R Z5837 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z6905,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z988,Z6114,Z988,Z988⟩,⟨Z1754,Z7308,Z1754,Z1754⟩,(R u128 (R u120 Z2884 120) 128),Z4470⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4852 u8 8) u42 42) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,Z6418,Z1196,Z1196⟩,(R Z2183 u108 108),Z3319⟩,⟨⟨(R u65 Z452 65),(R Z5290 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z6586,Z1392,Z1392⟩,(R u49 Z2495 49),Z3641⟩,⟨⟨(R u80 Z759 80),(R Z5986 u28 28),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1555 29),Z7025,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2694 49),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u84 Z1032 84),Z6152,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1848,(R Z7517 u28 28),Z1848,Z1848⟩,(R u60 Z2959 60),(R Z4670 u42 42)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4874 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u120 Z1236 120),Z6458,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R Z2239 u108 108),Z3434⟩,⟨⟨(R Z507 u76 76),Z5530,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,Z6662,Z1440,Z1440⟩,(R u49 Z2524 49),Z3767⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6022,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z7099,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2770,Z4134⟩,⟨⟨(R u93 Z1077 93),Z6198,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z7608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z3004 60),(R (R Z4773 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4778 u8 8) u43 43) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z6218,Z1095,Z1095⟩,⟨Z1937,Z7656,Z1937,Z1937⟩,Z3042⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z6472,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2312 45),Z3456⟩,⟨⟨(R u12 Z518 12),(R (R Z5543 u36 36) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),Z6676,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2529 49),Z3795⟩,⟨⟨(R Z906 u20 20),Z6038,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7115,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2779,Z4194⟩⟩,⟨⟨⟨Z35,(R (R Z4815 u8 8) u72 72),Z35,Z35⟩,⟨Z1139,Z6354,Z1139,Z1139⟩,⟨Z1974,(R Z7710 u28 28),Z1974,Z1974⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z291,(R Z5108 u42 42),Z291,Z291⟩,⟨Z1345,(R Z6512 u28 28),Z1345,Z1345⟩,(R u45 Z2337 45),Z3527⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5724,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1495 93),(R Z6753 u28 28),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨(R Z958 u20 20),Z6080,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2869 120),(R Z4382 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4838 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,Z6390,Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z7844,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5226,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1376,Z6554,Z1376,Z1376⟩,(R u109 Z2412 109),Z3596⟩,⟨⟨(R u80 Z711 80),Z5956,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),Z6951,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R u84 Z1020 84),Z6124,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1765,Z7493,Z1765,Z1765⟩,(R u113 Z2921 113),Z4550⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z6432,Z1201,Z1201⟩,(R Z2188 u108 108),Z3337⟩,⟨⟨(R u12 Z470 12),Z5434,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1400,Z6608,Z1400,Z1400⟩,(R u113 Z2508 113),Z3651⟩,⟨⟨(R u80 Z813 80),Z5996,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1566 29),Z7049,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2720 113),(R (R (R Z4023 u8 8) u42 42) u72 72)⟩,⟨⟨(R u84 Z1038 84),Z6162,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1857,Z7540,Z1857,Z1857⟩,Z2991,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4799 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z6242,Z1105,Z1105⟩,⟨Z1957,Z7674,Z1957,Z1957⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4887 u8 8) u42 42) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z6480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2316 109),Z3463⟩,⟨⟨Z554,(R (R Z5560 u43 43) u103 103),Z554,Z554⟩,⟨(R u29 Z1483 29),Z6682,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2549 113),Z3813⟩,⟨⟨(R u84 Z922 84),Z6052,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7122 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2802,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4820 u8 8) u43 43) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z6362,Z1144,Z1144⟩,⟨Z1984,(R Z7725 u28 28),Z1984,Z1984⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z295 u72 72),(R Z5141 u42 42),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,(R Z6520 u28 28),Z1349,Z1349⟩,(R u109 Z2357 109),Z3542⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5761 u36 36) u42 42) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z6798,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2586 49),Z3880⟩,⟨⟨(R u84 Z968 84),Z6088,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1735 u36 36),Z7207,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u128 (R u120 Z2875 120) 128),(R Z4392 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4843 u8 8) u43 43) u72 72),Z88,Z88⟩,⟨Z1187,Z6402,Z1187,Z1187⟩,(R u109 Z2122 109),(R u128 Z3300 128)⟩,⟨⟨(R Z352 u103 103),(R Z5248 u36 36),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1382 u28 28),Z6562,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u128 (R u80 Z2471 80) 128),Z3616⟩,⟨⟨(R Z745 u16 16),Z5968,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),Z6979,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2628,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),Z6134,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1799,Z7504,Z1799,Z1799⟩,(R u113 Z2934 113),(R Z4586 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6440,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,Z2232,Z3353⟩,⟨⟨Z492,(R Z5471 u36 36),Z492,Z492⟩,⟨Z1406,Z6616,Z1406,Z1406⟩,(R u113 Z2513 113),Z3689⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6008,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1580 93),Z7064,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2742,(R (R (R Z4030 u8 8) u48 48) u72 72)⟩,⟨⟨Z1042,Z6182,Z1042,Z1042⟩,⟨(R Z1866 u108 108),Z7544,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2995 u124 124),(R (R (R Z4763 u8 8) u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4804 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z6254,Z1112,Z1112⟩,⟨Z1966,(R Z7689 u28 28),Z1966,Z1966⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z256,(R (R (R Z4893 u8 8) u43 43) u72 72),Z256,Z256⟩,⟨Z1304,Z6488,Z1304,Z1304⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨Z558,Z5662,Z558,Z558⟩,⟨(R u93 Z1487 93),Z6692,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2553 113),Z3825⟩,⟨⟨Z926,(R Z6060 u28 28),Z926,Z926⟩,⟨(R u128 (R u80 Z1648 80) 128),Z7133,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R Z2810 u56 56),Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4826 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z6370,Z1148,Z1148⟩,⟨Z2003,Z7761,Z2003,Z2003⟩,Z3209⟩,⟨⟨(R Z299 u72 72),(R Z5156 u36 36),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,Z6534,Z1354,Z1354⟩,(R u109 Z2364 109),Z3550⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5778 u36 36) u43 43),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z6897,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2590 49),Z3884⟩,⟨⟨(R u84 Z972 84),Z6096,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1751,Z7236,Z1751,Z1751⟩,(R u128 (R u120 Z2880 120) 128),Z4434⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z6412,Z1193,Z1193⟩,Z2179,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z5272 u36 36) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z6580,Z1388,Z1388⟩,(R u49 Z2491 49),Z3633⟩,⟨⟨(R u80 Z756 80),Z5980,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1552,(R Z6987 u28 28),Z1552,Z1552⟩,(R u120 (R u84 Z2667 84) 120),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R u84 Z1029 84),Z6146,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),Z7509,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 Z2947 60),Z4618⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 Z1231 120),(R Z6452 u28 28),(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R Z2236 u108 108),Z3375⟩,⟨⟨Z504,Z5521,Z504,Z504⟩,⟨Z1410,Z6656,Z1410,Z1410⟩,(R u113 Z2521 113),Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z7087,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2757 u56 56),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u29 Z1057 29),Z6188,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1870 u108 108),Z7569,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2999,(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4808 u8 8) u48 48) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z6274,Z1124,Z1124⟩,⟨Z1970,(R Z7706 u28 28),Z1970,Z1970⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z281,(R Z5063 u36 36),Z281,Z281⟩,⟨(R Z1329 u28 28),(R Z6500 u28 28),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨(R Z562 u76 76),(R Z5671 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z6714,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨Z936,Z6068,Z936,Z936⟩,⟨(R u128 (R u80 Z1652 80) 128),Z7149,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2831,Z4334⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4831 u8 8) u42 42) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z6382,Z1160,Z1160⟩,⟨Z2067,Z7806,Z2067,Z2067⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z323 u8 8),Z5192,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1358,Z6546,Z1358,Z1358⟩,(R u45 Z2397 45),Z3575⟩,⟨⟨(R Z694 u16 16),Z5874,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z6907,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2605 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),Z6116,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1760,Z7312,Z1760,Z1760⟩,(R u128 (R u120 Z2886 120) 128),(R Z4475 u36 36)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4853 u8 8) u43 43) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z6420,Z1197,Z1197⟩,(R Z2184 u108 108),Z3320⟩,⟨⟨Z455,(R Z5421 u36 36),Z455,Z455⟩,⟨Z1393,Z6588,Z1393,Z1393⟩,(R u49 Z2497 49),Z3642⟩,⟨⟨(R u80 Z760 80),(R Z5988 u28 28),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1556 29),Z7029,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2708 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u84 Z1033 84),Z6154,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1850,Z7523,Z1850,Z1850⟩,Z2964,Z4730⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4875 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6460,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R Z2240 u108 108),Z3451⟩,⟨⟨(R Z508 u76 76),Z5531,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),Z6664,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2525 49),Z3773⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6024,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z7103,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 Z2772 120),Z4136⟩,⟨⟨(R u93 Z1082 93),Z6202,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z7625,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z3006 60),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24595 ok24595)
